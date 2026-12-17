module

public import Parafree.HmlGeodesicAutomaton
public import Parafree.HmlHowson
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Regular languages with terminal padding
-/

noncomputable section

namespace Parafree.Dehn.Cayley.Machine

open scoped Classical

universe u v w

variable {A : Type v} {B : Type w} {Q R : Type u}

def trim (t : List (Option A)) := t.filterMap id

def Padded (t : List (Option A)) : Prop :=
  ∀ i, trim (t.take i) = (trim t).take i

@[simp] theorem padded_nil : Padded ([] : List (Option A)) := by intro i; simp [trim]

theorem trim_len (t : List (Option A)) : (trim t).length ≤ t.length :=
  List.length_filterMap_le _ _

@[simp] theorem trim_none (t : List (Option A)) : trim (t++[none]) = trim t := by simp [trim]
@[simp] theorem trim_some (t : List (Option A)) (x : A) :
    trim (t++[some x]) = trim t++[x] := by simp [trim]

theorem padded_snoc (t : List (Option A)) (a : Option A) :
    Padded (t++[a]) ↔ Padded t ∧ ((trim t).length < t.length → a = none) := by
  have hh := trim_len t
  have hp (i : ℕ) (_hi : t.length < i) (l : List (Option A)) (hl : l.length ≤ i) :
      trim (l.take i) = (trim l).take i := by
    rw [List.take_of_length_le hl,List.take_of_length_le ((trim_len _).trans hl)]
  constructor
  · intro h
    have hc : (trim t).length < t.length → a = none := by
      intro he
      cases a with
      | none => rfl
      | some x =>
        have hv := h t.length
        rw [List.take_append_of_le_length le_rfl,List.take_length,trim_some] at hv
        have := congrArg List.length hv
        rw [List.length_take,List.length_append,List.length_singleton] at this
        omega
    refine ⟨?_,hc⟩
    intro i
    by_cases hi : i ≤ t.length
    · have he := h i
      rw [List.take_append_of_le_length hi] at he
      cases a with
      | none => rwa [trim_none] at he
      | some x =>
        have hl : i ≤ (trim t).length :=
          hi.trans (le_of_not_gt fun h => Option.some_ne_none x (hc h))
        rwa [trim_some,List.take_append_of_le_length hl] at he
    exact hp i (by omega) _ (by omega)
  rintro ⟨h,hc⟩ i
  by_cases hi : i ≤ t.length
  · rw [List.take_append_of_le_length hi,h]
    cases a with
    | none => rw [trim_none]
    | some x =>
      have hl : i ≤ (trim t).length :=
        hi.trans (le_of_not_gt fun h => Option.some_ne_none x (hc h))
      rw [trim_some,List.take_append_of_le_length hl]
  exact hp i (by omega) _ (by simp;omega)

def pad (M : Machine A Q) : Machine (Option A) (Option (Q × Bool)) where
  start := some (M.start,false)
  step
    | none, _ => none
    | some (s,_), none => some (s,true)
    | some (_,true), some _ => none
    | some (s,false), some a => some (M.step s a,false)
  accept := {x | ∃ s b, x = some (s,b) ∧ s ∈ M.accept}

theorem run_pad (M : Machine A Q) (t : List (Option A)) :
    M.pad.run t = if Padded t then some (M.run (trim t),decide ((trim t).length < t.length))
      else none := by
  induction t using List.reverseRecOn with
  | nil => simp [trim,pad,Machine.run]
  | append_singleton t a ih =>
    rw [run_snoc,ih,padded_snoc]
    by_cases h : Padded t
    · have hh := trim_len t
      cases a with
      | none =>
        have hl : (trim t).length < t.length+1 := by omega
        simp [h,hl,pad]
      | some x =>
        by_cases he : (trim t).length < t.length <;> simp [h,he,pad,run_snoc]
    simp [h,pad]

theorem accepts_pad (M : Machine A Q) (t : List (Option A)) :
    M.pad.accepts t ↔ Padded t ∧ M.accepts (trim t) := by
  unfold accepts
  rw [run_pad]
  by_cases h : Padded t <;> by_cases he : (trim t).length < t.length <;> simp [h,he,pad]

end Parafree.Dehn.Cayley.Machine

end

/-!
## Products of recognizers and synchronous input tapes
-/

noncomputable section

namespace Parafree.Dehn.Cayley.Machine

open scoped Classical

universe u v w

variable {A : Type v} {B : Type w} {Q R : Type u}

def both (M : Machine A Q) (N : Machine A R) : Machine A (Q × R) where
  start := (M.start,N.start)
  step x a := (M.step x.1 a,N.step x.2 a)
  accept := M.accept ×ˢ N.accept

theorem accepts_both (M : Machine A Q) (N : Machine A R) (t : List A) :
    (M.both N).accepts t ↔ M.accepts t ∧ N.accepts t := by
  have he : (M.both N).run t = (M.run t,N.run t) := by
    induction t using List.reverseRecOn with
    | nil => rfl
    | append_singleton t a ih => rw [run_snoc,ih,run_snoc,run_snoc];rfl
  unfold accepts
  rw [he]
  rfl

def pre (M : Machine A Q) (f : B → A) : Machine B Q where
  start := M.start
  step x b := M.step x (f b)
  accept := M.accept

theorem accepts_pre (M : Machine A Q) (f : B → A) (t : List B) :
    (M.pre f).accepts t ↔ M.accepts (t.map f) := by
  have he : (M.pre f).run t = M.run (t.map f) := by
    induction t using List.reverseRecOn with
    | nil => rfl
    | append_singleton t a ih => rw [run_snoc,ih,List.map_append,List.map_singleton,run_snoc];rfl
  unfold accepts
  rw [he]
  rfl

abbrev Pair (A : Type v) := Option A × Option A

def left (t : List (Pair A)) := trim (t.map Prod.fst)
def right (t : List (Pair A)) := trim (t.map Prod.snd)
def Active (t : List (Pair A)) := ∀ a ∈ t, a ≠ (none,none)

/-- Both words are padded only at the end, and neither can carry a
padding symbol when the other already has one. -/
def Convolution (t : List (Pair A)) :=
  Padded (t.map Prod.fst) ∧ Padded (t.map Prod.snd) ∧ Active t

theorem left_take {t : List (Pair A)} (h : Convolution t) (i : ℕ) :
    left (t.take i) = (left t).take i := by
  unfold left
  rw [List.map_take]
  exact h.1 i

theorem right_take {t : List (Pair A)} (h : Convolution t) (i : ℕ) :
    right (t.take i) = (right t).take i := by
  unfold right
  rw [List.map_take]
  exact h.2.1 i

theorem active_snoc (t : List (Pair A)) (a : Pair A) :
    Active (t++[a]) ↔ Active t ∧ a ≠ (none,none) := by
  simp only [Active,List.forall_mem_append,List.forall_mem_singleton]

theorem conv_snoc {t : List (Pair A)} (h : Convolution t) (a : Pair A)
    (hx : (left t).length < t.length → a.1 = none)
    (hy : (right t).length < t.length → a.2 = none) (ha : a ≠ (none,none)) :
    Convolution (t++[a]) := by
  unfold Convolution
  rw [List.map_append,List.map_append,List.map_singleton,List.map_singleton,padded_snoc,
    padded_snoc,active_snoc,List.length_map,List.length_map]
  exact ⟨⟨h.1,hx⟩,⟨h.2.1,hy⟩,h.2.2,ha⟩

end Parafree.Dehn.Cayley.Machine

end

/-!
## Every pair has a synchronous convolution
-/

noncomputable section

namespace Parafree.Dehn.Cayley.Machine

open scoped Classical

universe u v w

variable {A : Type v} {B : Type w} {Q R : Type u}

theorem convolution_of_words (u v : List A) :
    ∃ t, Convolution t ∧ left t = u ∧ right t = v ∧ t.length = max u.length v.length := by
  suffices hh : ∀ n, ∀ u v : List A, max u.length v.length = n →
      ∃ t, Convolution t ∧ left t = u ∧ right t = v ∧ t.length = n from hh _ _ _ rfl
  intro n
  induction n with
  | zero =>
    intro u v hn
    have hu := List.length_eq_zero_iff.mp (by omega : u.length = 0)
    have hv := List.length_eq_zero_iff.mp (by omega : v.length = 0)
    exact ⟨[],⟨padded_nil,padded_nil,by simp [Active]⟩,hu.symm,hv.symm,rfl⟩
  | succ n ih =>
    intro u v hn
    by_cases h : u.length = n+1
    · have h₀ : u ≠ [] := by intro e;rw [e,List.length_nil] at h;omega
      have hu : u.dropLast.length = n := by rw [List.length_dropLast];omega
      by_cases h' : v.length = n+1
      · have h₁ : v ≠ [] := by intro e;rw [e,List.length_nil] at h';omega
        have hv : v.dropLast.length = n := by rw [List.length_dropLast];omega
        obtain ⟨t,ht,hl,hr,he⟩ := ih u.dropLast v.dropLast (by omega)
        refine ⟨_,conv_snoc ht (some (u.getLast h₀),some (v.getLast h₁))
          (by rw [hl];omega) (by rw [hr];omega) (by simp),?_,?_,by simp [he]⟩
        · unfold left at *
          simp only [List.map_append,List.map_singleton,trim_some,hl,List.dropLast_append_getLast]
        unfold right at *
        simp only [List.map_append,List.map_singleton,trim_some,hr,List.dropLast_append_getLast]
      obtain ⟨t,ht,hl,hr,he⟩ := ih u.dropLast v (by omega)
      refine ⟨_,conv_snoc ht (some (u.getLast h₀),none)
        (by rw [hl];omega) (fun _ => rfl) (by simp),?_,?_,by simp [he]⟩
      · unfold left at *
        simp only [List.map_append,List.map_singleton,trim_some,hl,List.dropLast_append_getLast]
      unfold right at *
      simp only [List.map_append,List.map_singleton,trim_none,hr]
    have h₁ : v ≠ [] := by intro e;rw [e,List.length_nil] at hn;omega
    have hv : v.dropLast.length = n := by rw [List.length_dropLast];omega
    obtain ⟨t,ht,hl,hr,he⟩ := ih u v.dropLast (by omega)
    refine ⟨_,conv_snoc ht (none,some (v.getLast h₁))
      (fun _ => rfl) (by rw [hr];omega) (by simp),?_,?_,by simp [he]⟩
    · unfold left at *
      simp only [List.map_append,List.map_singleton,trim_none,hl]
    unfold right at *
    simp only [List.map_append,List.map_singleton,trim_some,hr,List.dropLast_append_getLast]

end Parafree.Dehn.Cayley.Machine

end

/-!
## A bounded offset machine on synchronized pairs
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {u v w : List (α × Bool)} {e : α × Bool}

open Machine

variable {R : ℕ} {t : List (Pair (α × Bool))} {s : Pair (α × Bool)}

def value (C : Cayley G α) : Option (α × Bool) → G
  | none => 1
  | some e => C.gen e

def delta (C : Cayley G α) (a : G) (t : List (Pair (α × Bool))) :=
  (C.read (left t))⁻¹ * (a*C.read (right t))

theorem delta_snoc (C : Cayley G α) (a : G) (t : List (Pair (α × Bool)))
    (s : Pair (α × Bool)) :
    C.delta a (t++[s]) = (C.value s.1)⁻¹ * C.delta a t * C.value s.2 := by
  rcases s with ⟨_|x,_|y⟩ <;> simp [delta,value,left,right,mul_inv_rev,mul_assoc]

def restrict (C : Cayley G α) (R : ℕ) (g : G) : Option (C.Window R) :=
  if h : C.dist 1 g ≤ R then some ⟨g,h⟩ else none

def comparePair (C : Cayley G α) (R : ℕ) (a b : G) :
    Machine (Pair (α × Bool)) (Option (C.Window R)) where
  start := C.restrict R a
  step
    | none,_ => none
    | some x,s => if s = (none,none) then none else
        C.restrict R ((C.value s.1)⁻¹ * x.val * C.value s.2)
  accept := {x | ∃ d : C.Window R, x = some d ∧ d.val = b}

def Close (C : Cayley G α) (R : ℕ) (a : G) (t : List (Pair (α × Bool))) : Prop :=
  Active t ∧ ∀ i ≤ t.length, C.dist 1 (C.delta a (t.take i)) ≤ R

theorem close_snoc (C : Cayley G α) (a : G) (t : List (Pair (α × Bool)))
    (s : Pair (α × Bool)) :
    C.Close R a (t++[s]) ↔ C.Close R a t ∧ s ≠ (none,none) ∧ C.dist 1 (C.delta a (t++[s])) ≤ R := by
  unfold Close
  rw [active_snoc]
  constructor
  · rintro ⟨⟨ht,hs⟩,hh⟩
    refine ⟨⟨ht,?_⟩,hs,by simpa only [List.take_length] using hh _ le_rfl⟩
    intro i hi
    have := hh i (by simp;omega)
    rwa [List.take_append_of_le_length hi] at this
  rintro ⟨⟨ht,hh⟩,hs,he⟩
  refine ⟨⟨ht,hs⟩,?_⟩
  intro i hi
  by_cases hn : i ≤ t.length
  · rw [List.take_append_of_le_length hn]
    exact hh i hn
  rw [List.take_of_length_le (by simp;omega : (t++[s]).length ≤ i)]
  exact he

theorem close_full (ht : C.Close R a t) : C.dist 1 (C.delta a t) ≤ R := by
  simpa only [List.take_length] using ht.2 _ le_rfl

end Parafree.Dehn.Cayley

end

/-!
## Correctness of the offset automaton
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {u v w : List (α × Bool)} {e : α × Bool}

open Machine

variable {R : ℕ} {t : List (Pair (α × Bool))} {s : Pair (α × Bool)}

theorem run_compare (C : Cayley G α) (R : ℕ) (a b : G) (t : List (Pair (α × Bool))) :
    (C.comparePair R a b).run t =
      if h : C.Close R a t then some (⟨C.delta a t,close_full h⟩ : C.Window R) else none := by
  induction t using List.reverseRecOn with
  | nil => simp [comparePair,restrict,Close,delta,left,right,trim,Active]
  | append_singleton t s ih =>
    rw [run_snoc,ih]
    by_cases h : C.Close R a t
    · rw [dif_pos h]
      by_cases hs : s = (none,none)
      · have hn : ¬ C.Close R a (t++[s]) := fun hh => ((C.close_snoc a t s).mp hh).2.1 hs
        rw [dif_neg hn]
        simp [comparePair,hs]
      have he : C.Close R a (t++[s]) ↔ C.dist 1 (C.delta a (t++[s])) ≤ R := by
        rw [close_snoc]
        simp [h,hs]
      by_cases hh : C.Close R a (t++[s])
      · rw [dif_pos hh]
        change (if s = (none,none) then none else
          C.restrict R ((C.value s.1)⁻¹ * C.delta a t * C.value s.2)) = _
        rw [if_neg hs,← delta_snoc,restrict,dif_pos (he.mp hh)]
      rw [dif_neg hh]
      change (if s = (none,none) then none else
        C.restrict R ((C.value s.1)⁻¹ * C.delta a t * C.value s.2)) = _
      rw [if_neg hs,← delta_snoc,restrict,dif_neg (mt he.mpr hh)]
    have hn : ¬ C.Close R a (t++[s]) := fun hh => h ((C.close_snoc a t s).mp hh).1
    rw [dif_neg h,dif_neg hn]
    rfl

theorem accepts_compare (C : Cayley G α) (R : ℕ) (a b : G) (t : List (Pair (α × Bool))) :
    (C.comparePair R a b).accepts t ↔ C.Close R a t ∧ C.delta a t = b := by
  unfold accepts
  rw [run_compare]
  by_cases h : C.Close R a t
  · rw [dif_pos h]
    simp [comparePair,h]
    exact fun e => e ▸ close_full h
  rw [dif_neg h]
  simp [comparePair,h]

theorem ThinTriangles.close_conv (h : C.ThinTriangles k) (ht : Convolution t)
    (hu : C.Geodesic (left t)) (hv : C.Geodesic (right t))
    (ha : C.dist 1 a ≤ 1) (hb : C.dist 1 b ≤ 1) (he : C.delta a t = b) :
    C.Close (4*k+5) a t := by
  have he' : C.dist (C.read (left t)) (a*C.read (right t)) ≤ 1 := by
    rw [← C.dist_diff]
    exact (show C.dist 1 (C.delta a t) ≤ 1 by rwa [he])
  refine ⟨ht.2.2,?_⟩
  intro i _
  rw [delta,left_take ht,right_take ht,dist_diff]
  exact h.prefixes hu hv ha he' i

end Parafree.Dehn.Cayley

end

/-!
## Simultaneous left and right multiplier languages
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {u v w : List (α × Bool)} {e : α × Bool}

open Machine

variable {R : ℕ} {t : List (Pair (α × Bool))} {s : Pair (α × Bool)}

def Recognizable {A : Type u} (L : List A → Prop) : Prop :=
  ∃ (Q : Type u) (_ : Finite Q) (M : Machine A Q), ∀ w, M.accepts w ↔ L w

def multipliers (C : Cayley G α) (L : List (α × Bool) → Prop) (a b : G)
    (t : List (Pair (α × Bool))) :=
  Convolution t ∧ L (left t) ∧ L (right t) ∧
    C.read (left t)*b = a*C.read (right t)

def test (C : Cayley G α) (R : ℕ) (a b : G) :=
  (((C.challenger R).pad.pre (@Prod.fst (Option (α × Bool)) (Option (α × Bool)))).both
    ((C.challenger R).pad.pre Prod.snd)).both (C.comparePair R a b)

theorem ThinTriangles.test_spec (h : C.ThinTriangles k)
    (ha : C.dist 1 a ≤ 1) (hb : C.dist 1 b ≤ 1) (t : List (Pair (α × Bool))) :
    (C.test (4*k+5) a b).accepts t ↔ C.multipliers C.Geodesic a b t := by
  rw [test,accepts_both,accepts_both,accepts_pre,accepts_pre,accepts_pad,accepts_pad,
    h.geodesic_language,h.geodesic_language,accepts_compare]
  constructor
  · rintro ⟨⟨⟨h₁,hu⟩,⟨h₂,hv⟩⟩,hc,he⟩
    exact ⟨⟨h₁,h₂,hc.1⟩,hu,hv,(inv_mul_eq_iff_eq_mul.mp he).symm⟩
  rintro ⟨ht,hu,hv,he⟩
  have he' : C.delta a t = b := inv_mul_eq_iff_eq_mul.mpr he.symm
  exact ⟨⟨⟨ht.1,hu⟩,ht.2.1,hv⟩,h.close_conv ht hu hv ha hb he',he'⟩

theorem regular_geodesic {β : Type u} [Finite β] {D : Cayley G β}
    (h : D.ThinTriangles k) : Recognizable D.Geodesic :=
  ⟨_,inferInstance,D.challenger _,h.geodesic_language⟩

theorem regular_both {β : Type u} [Finite β] {D : Cayley G β}
    (h : D.ThinTriangles k) (ha : D.dist 1 a ≤ 1) (hb : D.dist 1 b ≤ 1) :
    Recognizable (D.multipliers D.Geodesic a b) :=
  ⟨_,inferInstance,D.test _ a b,h.test_spec ha hb⟩

end Parafree.Dehn.Cayley

end

/-!
## Corollary B.1, including finite state multipliers in both directions
-/

noncomputable section

namespace Parafree

open Dehn Pro

universe u

variable {α G : Type u} [Group G] {r : ℕ}

/-- A regular language onto G and synchronous multiplier automata.
The case a=1 tests right multiplication, b=1 tests left multiplication,
and a=b=1 is the equality automaton. -/
def Biautomatic (G : Type u) [Group G] : Prop :=
  ∃ (β : Type u) (_ : Finite β) (C : Cayley G β) (L : List (β × Bool) → Prop),
    Cayley.Recognizable L ∧ (∀ x, ∃ w, L w ∧ C.read w = x) ∧
    ∀ a b, C.dist 1 a ≤ 1 → C.dist 1 b ≤ 1 →
      Cayley.Recognizable (C.multipliers L a b)

theorem HasThinTriangles.biautomatic (h : HasThinTriangles G) : Biautomatic G := by
  obtain ⟨β,hβ,C,k,ht⟩ := h
  exact ⟨β,hβ,C,C.Geodesic,Cayley.regular_geodesic ht,C.words,
    fun _ _ ha hb => Cayley.regular_both ht ha hb⟩

theorem WordHyperbolic.biautomatic (h : WordHyperbolic G) : Biautomatic G :=
  h.thin_triangles.biautomatic

/-- B.1. Only the last three conclusions need finite generation. -/
theorem Pro.FreeQuotients.corollaryB1 (h : FreeQuotients G α)
    (hs : (⨅ n, lowerCentral G n) = ⊥) :
    Howson G ∧ (Group.FG G → WordHyperbolic G ∧ Biautomatic G ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : G →* Matrix.GeneralLinearGroup (Fin N) ℤ,
        Function.Injective f) := by
  refine ⟨h.howson hs,?_⟩
  intro hf
  obtain ⟨e,he⟩ := h.embed hs
  obtain ⟨hw,hs'⟩ := hyperbolic_special he
  exact ⟨hw,hw.biautomatic,hs'.integrallyLinear.positive⟩

theorem IsParafree.biautomatic [Group.FG G] (h : IsParafree G r) : Biautomatic G :=
  ((h.free_quotients.corollaryB1 h.1).2 inferInstance).2.1

end Parafree

end
