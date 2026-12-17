module

public import Parafree.LeadingWord
import Lean.Elab.Tactic.Omega

/-!
# Elimination in a prefix code of Lyndon words
-/

@[expose] public section

namespace Parafree.Magnus

universe u

open scoped commutatorElement

structure Entry (α : Type u) where
  word : List α
  val : FreeGroup α

variable {α : Type u} [LinearOrder α]

def bracket (x y : Entry α) : Entry α := ⟨x.word ++ y.word, ⁅x.val,y.val⁆⟩

/-- An alphabet of group elements with distinct, prefix-free leading words. -/
structure Code (S : Set (Entry α)) (N : ℕ) : Prop where
  lead : ∀ x ∈ S, Leads x.val x.word
  bound : ∀ x ∈ S, x.word.length ≤ N
  no_prefix : ∀ x ∈ S, ∀ y ∈ S, x.word <+: y.word → x = y

structure First (S : Set (Entry α)) (x : Entry α) : Prop where
  mem : x ∈ S
  min : ∀ y ∈ S, x.word ≤ y.word

/-- The letters (ad x)^k y for k ≥ 0 and y distinct from x. -/
inductive Derived (S : Set (Entry α)) (x : Entry α) : Entry α → Prop
  | base (y : Entry α) (h : y ∈ S) (ne : y ≠ x) : Derived S x y
  | step {y : Entry α} (hy : Derived S x y) : Derived S x (bracket x y)

def nextCode (S : Set (Entry α)) (x : Entry α) (N : ℕ) : Set (Entry α) :=
  {z | Derived S x z ∧ z.word.length ≤ N}

def hull (S : Set (Entry α)) (N : ℕ) : Set (List α) :=
  {w | w.length ≤ N ∧ ∃ x ∈ S, x.word <+: w}

variable {S : Set (Entry α)} {N : ℕ} {x y z : Entry α}

omit [LinearOrder α] in
theorem Derived.head (hx : x ∈ S) (h : Derived S x y) :
    ∃ a ∈ S, a.word <+: y.word := by
  cases h with
  | base _ ha _ => exact ⟨y,ha,List.prefix_rfl⟩
  | step hy => exact ⟨x,hx,List.prefix_append _ _⟩

theorem Derived.lt (hS : Code S N) (hx : First S x) (h : Derived S x y) :
    x.word < y.word := by
  cases h with
  | base _ ha hn =>
    refine (hx.min y ha).lt_of_ne (fun he => hn ?_)
    exact hS.no_prefix _ ha _ hx.mem (by rw [he])
  | @step a ha =>
    have hn : a.word ≠ [] := by
      obtain ⟨b,hb,u,he⟩ := ha.head hx.mem
      rw [← he]
      simp [(hS.lead b hb).word.ne]
    change x.word < x.word ++ a.word
    refine (lex_append_le _ _).lt_of_ne ?_
    intro he
    have e := congrArg List.length he
    rw [List.length_append] at e
    exact hn (List.length_eq_zero_iff.mp (by omega))

theorem Derived.lead (hS : Code S N) (hx : First S x) (h : Derived S x y) :
    Leads y.val y.word := by
  induction h with
  | base a ha _ => exact hS.lead a ha
  | step ha ih => exact (hS.lead _ hx.mem).bracket ih (ha.lt hS hx)

theorem Code.equal_head (hS : Code S N) (hx : x ∈ S) (hy : y ∈ S)
    {w : List α} (px : x.word <+: w) (py : y.word <+: w) : x = y := by
  rcases List.prefix_or_prefix_of_prefix px py with h | h
  · exact hS.no_prefix x hx y hy h
  exact (hS.no_prefix y hy x hx h).symm

theorem Derived.prefix (hS : Code S N) (hx : x ∈ S) (hy : Derived S x y)
    (hz : Derived S x z) (hp : y.word <+: z.word) : y = z := by
  induction hy generalizing z with
  | base b hb hn =>
    cases hz with
    | base _ hc _ => exact hS.no_prefix b hb z hc hp
    | step hc => exact False.elim (hn (hS.equal_head hb hx hp (List.prefix_append _ _)))
  | @step b hb ih =>
    cases hz with
    | base _ hc hn =>
      have h : x.word <+: z.word := (List.prefix_append x.word b.word).trans hp
      exact False.elim (hn (hS.no_prefix x hx z hc h).symm)
    | @step c hc =>
      obtain ⟨u,hu⟩ := hp
      change (x.word ++ b.word) ++ u = x.word ++ c.word at hu
      rw [List.append_assoc] at hu
      exact congrArg (bracket x) (ih hc ⟨u, List.append_cancel_left hu⟩)

theorem Code.next (hS : Code S N) (hx : First S x) : Code (nextCode S x N) N where
  lead _ h := h.1.lead hS hx
  bound _ h := h.2
  no_prefix _ h _ h' hp := h.1.prefix hS hx.mem h'.1 hp

theorem Code.first_mem (hS : Code S N) (hx : First S x) : x.word ∈ hull S N :=
  ⟨hS.bound _ hx.mem,x,hx.mem,List.prefix_rfl⟩

theorem Code.not_mem_next (hS : Code S N) (hx : First S x) :
    x.word ∉ hull (nextCode S x N) N := by
  rintro ⟨_,z,hz,u,he⟩
  exact (hz.1.lt hS hx).not_ge (he ▸ lex_append_le z.word u)

theorem Code.hull_ssubset (hS : Code S N) (hx : First S x) :
    hull (nextCode S x N) N ⊂ hull S N := by
  refine ⟨?_,fun h => hS.not_mem_next hx (h (hS.first_mem hx))⟩
  rintro w ⟨hw,z,hz,hp⟩
  obtain ⟨a,ha,pa⟩ := hz.1.head hx.mem
  exact ⟨hw,a,ha,pa.trans hp⟩

end Parafree.Magnus
