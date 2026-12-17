module

public import Parafree.BoundedFragments
public import Mathlib.Data.List.Induction
import Lean.Elab.Tactic.Omega

/-!
# The common segment in a product of two reduced words
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

theorem maximal_overlap (a b : P.Tape) (ha : FreeGroup.IsReduced a) (hb : FreeGroup.IsReduced b) :
    ∃ u c v : P.Tape, a = u ++ FreeGroup.invRev c ∧ b = c ++ v ∧
      FreeGroup.IsReduced (u ++ v) := by
  induction a using List.reverseRecOn generalizing b with
  | nil => exact ⟨[],[],b,rfl,rfl,hb⟩
  | append_singleton m x ih =>
    by_cases hr : FreeGroup.IsReduced ((m++[x]) ++ b)
    · exact ⟨_,[],b,(List.append_nil _).symm,rfl,hr⟩
    cases b with
    | nil => exact False.elim (hr (by rw [List.append_nil]; exact ha))
    | cons y l =>
      have he : x.1 = y.1 ∧ x.2 ≠ y.2 := by
        by_contra hn
        apply hr
        apply List.IsChain.append ha hb
        intro u hu v hv
        have eu : x = u := by simpa using hu
        have ev : y = v := by simpa using hv
        subst u v
        intro h
        exact of_not_not fun hne => hn ⟨h,hne⟩
      have ex : [x] = FreeGroup.invRev [y] := by
        have hx : x.2 = !y.2 := by
          suffices ∀ b c : Bool, b ≠ c → b = !c from this _ _ he.2
          decide
        exact congrArg (fun z => [z]) (Prod.ext he.1 hx)
      have h₁ := ha.infix (show m.IsInfix (m ++ [x]) from List.infix_append_left)
      have h₂ := hb.infix (show l.IsInfix (y::l) from List.infix_append_right (l₁ := [y]))
      obtain ⟨u,c,v,hu,hv,hh⟩ := ih l h₁ h₂
      refine ⟨u,y::c,v,?_,?_,hh⟩
      · rw [hu,ex,List.append_assoc,← FreeGroup.invRev_cons]
      rw [hv,List.cons_append]

end Parafree.Coherence.SplitHNN

end

/-!
## Marked reduced blocks and the prohibition on opposite overlaps
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

structure Block where
  w : P.Tape
  mark : Bool

variable {P}

namespace Block

variable {a b z : P.Block} {l r : List P.Block} {x y : P.B} {u c v : P.Tape} {C : ℕ}

def value (a : P.Block) := P.read a.w
def amount (a : P.Block) := if a.mark then a.w.length else 0
def trim (a : P.Block) (w : P.Tape) : P.Block := ⟨w,a.mark⟩

structure Good (a : P.Block) (C : ℕ) : Prop where
  reduced : FreeGroup.IsReduced a.w
  pure : a.mark = true → P.pureA a.w
  bound : a.mark = false → ∀ u : P.Tape, u.IsInfix a.w → P.pureA u → u.length ≤ C

theorem Good.trim (h : a.Good C) (hu : u.IsInfix a.w) : (a.trim u).Good C :=
  ⟨h.reduced.infix hu,fun ht => P.pure_sub (h.pure ht) hu.sublist,
    fun hf _ hv => h.bound hf _ (hv.trans hu)⟩

/-- In a polygon with intervening product x, two marked sides cannot
traverse the same nonempty subpath in opposite directions. -/
def Guard (a b : P.Block) (x : P.B) : Prop :=
  a.mark = true → b.mark = true →
    ∀ m n s t c : P.Tape, a.w = m ++ FreeGroup.invRev c ++ n → b.w = s ++ c ++ t →
      P.read n * x * P.read s = 1 → c = []

def Safe (a : P.Block) (x : P.B) : List P.Block → Prop
  | [] => True
  | b::l => a.Guard b x ∧ a.Safe (x*b.value) l

def Compatible (l : List P.Block) (C : ℕ) : Prop :=
  match l with
  | [] => True
  | a::r => a.Good C ∧ a.Safe 1 r ∧ Compatible r C

def flat : List P.Block → P.Tape
  | [] => []
  | a::l => a.w ++ flat l

def total : List P.Block → ℕ
  | [] => 0
  | a::l => a.amount + total l

theorem total_le (l : List P.Block) : total l ≤ (flat l).length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [total,flat,List.length_append]
    exact Nat.add_le_add (by unfold amount; split <;> omega) ih

theorem safe_iff (z : P.Block) (x : P.B) (l : List P.Block) :
    z.Safe x l ↔ ∀ (p : List P.Block) (b : P.Block) (q : List P.Block),
      l = p ++ b::q → z.Guard b (x * P.read (flat p)) := by
  induction l generalizing x with
  | nil => simp [Safe]
  | cons a l ih =>
    rw [Safe,ih]
    constructor
    · rintro ⟨h₁,h₂⟩ (_|⟨d,p⟩) b q he
      · simp only [List.nil_append,List.cons.injEq] at he
        rw [flat,P.read_nil,mul_one,← he.1]
        exact h₁
      simp only [List.cons_append,List.cons.injEq] at he
      rw [flat,P.read_append,← he.1,← mul_assoc]
      exact h₂ p b q he.2
    intro h
    refine ⟨?_,?_⟩
    · simpa only [flat,P.read_nil,mul_one] using h [] a l rfl
    intro p b q he
    simpa only [flat,P.read_append,value,mul_assoc] using h (a::p) b q (congrArg (List.cons a) he)

end Block

end Parafree.Coherence.SplitHNN

end

/-!
## Transporting the nonintersection condition across a free reduction
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

variable {P}

namespace Block

variable {a b z : P.Block} {l r : List P.Block} {x y : P.B} {u c v : P.Tape} {C : ℕ}

theorem Guard.finish (h : z.Guard a x) (e : a.w = u ++ v) :
    z.Guard (a.trim u) x := by
  intro hz ha m n s t d eh ef he
  refine h hz ha m n s (t++v) d eh ?_ he
  change u = _ at ef
  rw [e,ef,List.append_assoc]

theorem Guard.start (h : z.Guard b x) (e : b.w = u ++ v) :
    z.Guard (b.trim v) (x * P.read u) := by
  intro hz hb m n s t d eh ef he
  apply h hz hb m n (u++s) t d eh
  · change v = _ at ef
    rw [e,ef]
    simp only [List.append_assoc]
  rw [P.read_append]
  simpa only [mul_assoc] using he

theorem Guard.shorten (h : a.Guard b x) (e : a.w = u ++ v) :
    (a.trim u).Guard b (P.read v * x) := by
  intro ha hb m n s t d eh ef he
  refine h ha hb m (n++v) s t d ?_ ef ?_
  · change u = _ at eh
    rw [e,eh,List.append_assoc]
  rw [P.read_append]
  simpa only [mul_assoc] using he

theorem Safe.shorten (h : a.Safe x l) (e : a.w = u ++ v) :
    (a.trim u).Safe (P.read v * x) l := by
  induction l generalizing x with
  | nil => trivial
  | cons b l ih =>
    rw [Safe] at h ⊢
    rw [mul_assoc]
    exact ⟨h.1.shorten e,ih h.2⟩

theorem value_pair (ha : a.w = u ++ FreeGroup.invRev c) (hb : b.w = c ++ v) :
    a.value * b.value = (a.trim u).value * (b.trim v).value := by
  simp only [value,trim,ha,hb,P.read_append,P.read_rev,mul_assoc,inv_mul_cancel_left]

theorem Safe.pair (h : z.Safe x (a::b::l)) (ha : a.w = u ++ FreeGroup.invRev c)
    (hb : b.w = c ++ v) : z.Safe x (a.trim u::b.trim v::l) := by
  rw [Safe,Safe] at h ⊢
  refine ⟨h.1.finish ha,?_,?_⟩
  · have hh := h.2.1.start hb
    have e : x * a.value * P.read c = x * (a.trim u).value := by
      simp only [value,trim,ha,P.read_append,P.read_rev,mul_assoc,inv_mul_cancel,mul_one]
    rw [e] at hh
    exact hh
  rw [mul_assoc,← value_pair ha hb,← mul_assoc]
  exact h.2.2

theorem Safe.cancel (h : z.Safe x (a::b::l)) (ha : a.w = u ++ FreeGroup.invRev c)
    (hb : b.w = c) : z.Safe x (a.trim u::l) := by
  have hh := h.pair ha (v := []) (hb.trans (List.append_nil _).symm)
  rw [Safe,Safe] at hh
  rw [show (b.trim []).value = 1 from P.read_nil,mul_one] at hh
  exact ⟨hh.1,hh.2.2⟩

theorem Safe.cross (h : a.Safe 1 (b::l)) (ha : a.w = u ++ FreeGroup.invRev c)
    (hb : b.w = c) : (a.trim u).Safe 1 l := by
  rw [Safe] at h
  have hh := h.2.shorten ha
  rw [one_mul,value,hb,P.read_rev,inv_mul_cancel] at hh
  exact hh

end Block

end Parafree.Coherence.SplitHNN

end

/-!
## Each maximal cancellation discards at most one bounded charge
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

variable {P}

namespace Block

variable {a b z : P.Block} {l r : List P.Block} {x y : P.B} {u c v : P.Tape} {C : ℕ}

theorem Guard.bound (hg : a.Guard b 1) (ha : a.Good C) (hb : b.Good C)
    (e : a.w = u ++ FreeGroup.invRev c) (f : b.w = c ++ v) :
    a.amount + b.amount ≤ (a.trim u).amount + (b.trim v).amount + C := by
  have hi : (FreeGroup.invRev c).IsInfix a.w := by rw [e]; exact List.infix_append_right
  have hj : c.IsInfix b.w := by rw [f]; exact List.infix_append_left
  cases h₁ : a.mark <;> cases h₂ : b.mark
  · simp [amount,trim,h₁,h₂]
  · have hc := P.pure_sub (hb.pure h₂) hj.sublist
    have hh := ha.bound h₁ _ hi (P.pure_rev hc)
    rw [FreeGroup.invRev_length] at hh
    simp only [amount,trim,h₁,h₂,if_true,Bool.false_eq_true,if_false,f,List.length_append]
    omega
  · have hc := P.pure_sub (ha.pure h₁) hi.sublist
    have hp := P.pure_rev hc
    rw [FreeGroup.invRev_invRev] at hp
    have hh := hb.bound h₂ _ hj hp
    simp only [amount,trim,h₁,h₂,if_true,Bool.false_eq_true,if_false,e,List.length_append,
      FreeGroup.invRev_length]
    omega
  have he : c = [] := by
    refine hg h₁ h₂ u [] [] v c ?_ f ?_
    · rwa [List.append_nil]
    rw [P.read_nil,mul_one,mul_one]
  rw [he] at e f
  simp only [FreeGroup.invRev_empty,List.append_nil,List.nil_append] at e f
  simp only [amount,trim,e,f,h₁,h₂,if_true]
  omega

theorem read_pair (ha : a.w = u ++ FreeGroup.invRev c) (hb : b.w = c ++ v)
    (l : List P.Block) :
    P.read (flat (a::b::l)) = P.read (flat (a.trim u::b.trim v::l)) := by
  rw [flat,flat,flat,flat,P.read_append,P.read_append,P.read_append,P.read_append]
  rw [← mul_assoc,← mul_assoc (P.read (a.trim u).w)]
  exact congrArg (· * P.read (flat l)) (value_pair ha hb)

def Covers (l r : List P.Block) : Prop :=
  ∀ (z : P.Block) (x : P.B), z.Safe x l → z.Safe x r

def Output (C : ℕ) (l r : List P.Block) : Prop :=
  (∀ a ∈ r, a.Good C) ∧ FreeGroup.IsReduced (flat r) ∧
  P.read (flat l) = P.read (flat r) ∧ Covers l r

theorem Output.trans {s : List P.Block} (h : Output C r s)
    (e : P.read (flat l) = P.read (flat r)) (z : Covers l r) : Output C l s :=
  ⟨h.1,h.2.1,e.trans h.2.2.1,fun a x h' => h.2.2.2 a x (z _ _ h')⟩

end Block

end Parafree.Coherence.SplitHNN

end

/-!
## Adding a reduced block at the beginning of a reduced stack
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

variable {P}

namespace Block

variable {a b z : P.Block} {l r : List P.Block} {x y : P.B} {u c v : P.Tape} {C : ℕ}

theorem merge (ha : a.Good C) (hl : ∀ b ∈ l, b.Good C)
    (hr : FreeGroup.IsReduced (flat l)) (hs : a.Safe 1 l) :
    ∃ r : List P.Block, Output C (a::l) r ∧
      a.amount + total l + C*r.length ≤ total r + C*(l.length+2) := by
  induction l generalizing a with
  | nil =>
    refine ⟨[a],⟨?_,?_,rfl,fun _ _ h => h⟩,?_⟩
    · simpa only [List.forall_mem_singleton] using ha
    · simpa only [flat,List.append_nil] using ha.reduced
    simp [total]
    omega
  | cons b l ih =>
    obtain ⟨hb,hl'⟩ := List.forall_mem_cons.mp hl
    obtain ⟨u,c,v,hu,hv,he⟩ := P.maximal_overlap a.w b.w ha.reduced hb.reduced
    have hu' := ha.trim (show u.IsInfix a.w by rw [hu]; exact List.infix_append_left)
    have hv' := hb.trim (show v.IsInfix b.w by rw [hv]; exact List.infix_append_right)
    have ht := (show a.Guard b 1 from (show a.Guard b 1 ∧ a.Safe (1*b.value) l from hs).1).bound
      ha hb hu hv
    have eq := read_pair hu hv l
    by_cases hn : v = []
    · subst v
      rw [List.append_nil] at hv
      have hlred := hr.infix (show (flat l).IsInfix (flat (b::l)) by
        rw [flat]; exact List.infix_append_right)
      obtain ⟨r,hout,hbound⟩ := ih hu' hl' hlred (hs.cross hu hv)
      have hz : (b.trim []).amount = 0 := by cases e : b.mark <;> simp [amount,trim,e]
      have eq' : P.read (flat (a::b::l)) = P.read (flat (a.trim u::l)) := by
        simpa only [flat,trim,List.nil_append] using eq
      refine ⟨r,hout.trans eq' (fun _ _ h => h.cancel hu hv),?_⟩
      rw [total,List.length_cons,show l.length+1+2=l.length+2+1 by omega,Nat.mul_succ]
      omega
    refine ⟨a.trim u::b.trim v::l,⟨?_,?_,eq,fun _ _ h => h.pair hu hv⟩,?_⟩
    · exact List.forall_mem_cons.mpr ⟨hu',List.forall_mem_cons.mpr ⟨hv',hl'⟩⟩
    · have hvr : FreeGroup.IsReduced (v ++ flat l) := by
        apply hr.infix
        rw [flat,hv,List.append_assoc]
        exact List.infix_append_right
      change FreeGroup.IsReduced (u ++ (v ++ flat l))
      rw [← List.append_assoc]
      exact he.append_overlap hvr hn
    simp only [total,List.length_cons]
    rw [show l.length+1+2=l.length+1+1+1 by omega,Nat.mul_succ C (l.length+1+1)]
    omega

end Block

end Parafree.Coherence.SplitHNN

end

/-!
## The linear inequality for a closed list of compatible blocks
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

variable {P}

namespace Block

variable {a b z : P.Block} {l r : List P.Block} {x y : P.B} {u c v : P.Tape} {C : ℕ}

theorem compress (h : Compatible l C) :
    ∃ r : List P.Block, Output C l r ∧ total l + C*r.length ≤ total r + 2*C*l.length := by
  induction l with
  | nil => exact ⟨[],⟨by simp,FreeGroup.IsReduced.nil,rfl,fun _ _ h => h⟩,by simp [total]⟩
  | cons a l ih =>
    rw [Compatible] at h
    obtain ⟨s,⟨h₁,h₂,h₃,h₄⟩,hh⟩ := ih h.2.2
    obtain ⟨r,hout,hbound⟩ := merge h.1 h₁ h₂ (h₄ _ _ h.2.1)
    have eq : P.read (flat (a::l)) = P.read (flat (a::s)) := by
      rw [flat,flat,P.read_append,P.read_append,h₃]
    have hc : Covers (a::l) (a::s) := by
      intro z x hz
      rw [Safe] at hz ⊢
      exact ⟨hz.1,h₄ _ _ hz.2⟩
    refine ⟨r,hout.trans eq hc,?_⟩
    rw [total,List.length_cons,Nat.mul_succ]
    rw [Nat.mul_add,Nat.mul_two] at hbound
    omega

theorem closed (h : Compatible l C) (he : P.read (flat l) = 1) :
    total l ≤ 2*C*l.length := by
  obtain ⟨r,⟨_,hr,heq,_⟩,hb⟩ := compress h
  have hre : flat r = [] := by
    rw [← P.word_read _ hr,← heq,he,word,map_one,FreeGroup.toWord_one]
  have hz := total_le r
  rw [hre,List.length_nil] at hz
  omega

end Block

end Parafree.Coherence.SplitHNN

end
