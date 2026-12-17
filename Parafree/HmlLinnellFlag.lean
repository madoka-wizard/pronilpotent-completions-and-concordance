module

public import Parafree.HmlLinnellLayer
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Iterating coefficient restrictions down the chosen flag
-/

noncomputable section

namespace Parafree.Fractions.Linnell

universe u

open scoped Classical
open HahnSeries

attribute [local instance] Skew.division

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {H J N K S : Subgroup G} {x y : M.D}


def push (hi : Independent M.act N) (B : Part M S N) :
    {J : Subgroup G} → CyclicFlag J N → Part M S J
  | _, .nil _ => B
  | _, .step A F => next A (F.over hi) (push hi B F)

theorem extend (hi : Independent M.act N) (hk : Independent M.act K)
    (B : Part M S N) (C : Part M S K)
    (T : CyclicFlag N K) (h : B.ring ≤ (push hk C T).ring)
    (F : CyclicFlag J N) :
    (push hi B F).ring ≤ (push hk C (T.append F)).ring := by
  induction F with
  | nil => exact h
  | step A F ih =>
    rw [CyclicFlag.append,push,push]
    intro x hx
    exact Supported.enlarge hx (ih hi B T h)

variable (R : Refinement M) (S : Subgroup G)

def start (h : R.admissible N) : Part M S N :=
  let _ := R.normal h
  base M R.prime S N

def part (h : R.admissible N) (F : CyclicFlag J N) :=
  push (R.independent h) (start R S h) F

abbrev ring (h : R.admissible N) (F : CyclicFlag J N) : Subring M.D := (part R S h F).ring

theorem mem_base (h : R.admissible J) :
    x ∈ ring R S h (.nil J) ↔ Terms M.act (J ⊓ S : Subgroup G) x := M.on_iff R.prime _

theorem mem_next (h : R.admissible N) (A : CyclicStep H J) (F : CyclicFlag H N) :
    x ∈ ring R S h (.step A F) ↔ Supported A (F.over (R.independent h)) (part R S h F) x :=
  Iff.rfl

theorem mem_hull (h : R.admissible N) (F : CyclicFlag J N)
    (hx : x ∈ ring R S h F) : x ∈ hull M.act (J ⊓ S) := by
  rw [← subfield]
  exact (part R S h F).le hx

theorem group (h : R.admissible N) (F : CyclicFlag J N) {g : G} (hg : g ∈ J ⊓ S) :
    M.act g ∈ ring R S h F :=
  (part R S h F).group (g := ⟨g,hg.2⟩) hg.1

theorem terms (h : R.admissible N) (F : CyclicFlag J N) {U : Set G}
    (hx : Terms M.act U x) (hu : U ⊆ (J ⊓ S : Subgroup G)) : x ∈ ring R S h F :=
  hx.into fun _ hg => group R S h F (hu hg)

theorem enlarge (h : R.admissible N) (F : CyclicFlag J N) (h' : R.admissible K)
    (T : CyclicFlag N K) : ring R S h F ≤ ring R S h' (T.append F) := by
  apply extend
  intro x hx
  exact terms R S h' T ((mem_base R S h).mp hx) (Set.Subset.refl _)

end Parafree.Fractions.Linnell

end

/-!
## Subgroup supports persist when a denominator is inverted
-/

noncomputable section

namespace Parafree.Fractions.Linnell

universe u

open scoped Classical
open HahnSeries

attribute [local instance] Skew.division

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {H J N K S : Subgroup G} {x y : M.D}


variable (R : Refinement M) (S : Subgroup G)

theorem inv_terms (h : R.admissible N) (F : CyclicFlag J N) {U : Set G}
    (hu : U ⊆ (J ⊓ S : Subgroup G)) (hs : Apart N U) (hx : Terms M.act U x) :
    x⁻¹ ∈ ring R S h F := by
  induction F generalizing U x with
  | nil J =>
    by_cases hn : x = 0
    · rw [hn,inv_zero];exact zero_mem _
    obtain ⟨g,hg⟩ := hx.nonempty hn
    obtain ⟨a,rfl⟩ := hx.one_term (g := g)
      (fun t ht => hs t ht g hg (J.mul_mem (hu ht).1 (J.inv_mem (hu hg).1)))
    exact M.inv_monomial R.prime _ a (hu hg)
  | @step H J N A F ih =>
    by_cases hn : x = 0
    · rw [hn,inv_zero];exact zero_mem _
    have ht := (mem_next R S h A F).mp (terms R S h _ hx hu)
    obtain ⟨g,hg,he,_,_⟩ := ht.leading hn
    refine (mem_next R S h A F).mpr (ht.inverse hn hg he ?_)
    have hsub : ((fun t => t*g⁻¹) '' U) ⊆ J := by
      rintro _ ⟨t,ha,rfl⟩
      exact J.mul_mem (hu ha).1 (J.inv_mem hg.1)
    have hc := A.take_terms (F.over (R.independent h)) (hx.right g⁻¹) hsub
    refine ih h ?_ ((hs.right g⁻¹).subset Set.inter_subset_left) hc
    rintro _ ⟨⟨t,ha,rfl⟩,hh⟩
    exact ⟨hh,S.mul_mem (hu ha).2 (S.inv_mem hg.2)⟩

theorem inv_deeper (h : R.admissible N) (F : CyclicFlag J N) (hx : x ∈ ring R S h F) :
    ∃ K, ∃ h' : R.admissible K, ∃ T : CyclicFlag J K,
      ring R S h F ≤ ring R S h' T ∧ x⁻¹ ∈ ring R S h' T := by
  induction F generalizing x with
  | nil J =>
    obtain ⟨U,hU,hsub,hx'⟩ := ((mem_base R S h).mp hx).finite
    obtain ⟨K,h',⟨T⟩,ht⟩ := R.separate h U hU
    exact ⟨K,h',T,enlarge R S h (.nil J) h' T,inv_terms R S h' T hsub ht hx'⟩
  | @step H J N A F ih =>
    by_cases hn : x = 0
    · exact ⟨N,h,.step A F,le_rfl,by rw [hn,inv_zero];exact zero_mem _⟩
    have hu := (mem_next R S h A F).mp hx
    obtain ⟨g,hg,he,hb,_⟩ := hu.leading hn
    obtain ⟨K,h',T,hle,hc⟩ := ih h hb
    have hle' : ring R S h (.step A F) ≤ ring R S h' (.step A T) :=
      fun _ hh => (mem_next R S h' A T).mpr
        (((mem_next R S h A F).mp hh).enlarge hle)
    exact ⟨K,h',.step A T,hle',(mem_next R S h' A T).mpr
      (((mem_next R S h' A T).mp (hle' hx)).inverse hn hg he hc)⟩

end Parafree.Fractions.Linnell

end

/-!
## Simultaneous choice of a flag with all coefficients in prescribed cosets
-/

noncomputable section

namespace Parafree.Fractions.Linnell

universe u

open scoped Classical
open HahnSeries

attribute [local instance] Skew.division

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {H J N K S : Subgroup G} {x y : M.D}


variable (R : Refinement M) (S : Subgroup G)

def Eventually (D : Subring M.D → Prop) : Prop :=
  ∀ {N} (h : R.admissible N) (F : CyclicFlag ⊤ N),
    ∃ K, ∃ h' : R.admissible K, ∃ T : CyclicFlag ⊤ K,
      ring R S h F ≤ ring R S h' T ∧ D (ring R S h' T)

theorem eventual (hx : x ∈ hull M.act S) : Eventually R S (fun W => x ∈ W) := by
  unfold hull at hx
  induction hx using Subfield.closure_induction with
  | mem _ h =>
    obtain ⟨g,hg,rfl⟩ := h
    exact fun {N} h F => ⟨N,h,F,le_rfl,group R S h F ⟨Subgroup.mem_top g,hg⟩⟩
  | one => exact fun {N} h F => ⟨N,h,F,le_rfl,one_mem _⟩
  | neg _ _ ih =>
    intro N h F
    obtain ⟨K,h',T,hle,hx⟩ := ih h F
    exact ⟨K,h',T,hle,neg_mem hx⟩
  | inv _ _ ih =>
    intro N h F
    obtain ⟨K,h',T,hle,hx⟩ := ih h F
    obtain ⟨L,h'',U,hle',hy⟩ := inv_deeper R S h' T hx
    exact ⟨L,h'',U,hle.trans hle',hy⟩
  | add _ _ _ _ ih ik =>
    intro N h F
    obtain ⟨K,h',T,hle,hx⟩ := ih h F
    obtain ⟨L,h'',U,hle',hy⟩ := ik h' T
    exact ⟨L,h'',U,hle.trans hle',add_mem (hle' hx) hy⟩
  | mul _ _ _ _ ih ik =>
    intro N h F
    obtain ⟨K,h',T,hle,hx⟩ := ih h F
    obtain ⟨L,h'',U,hle',hy⟩ := ik h' T
    exact ⟨L,h'',U,hle.trans hle',mul_mem (hle' hx) hy⟩

inductive Away (M : Model G p) (S J : Subgroup G) (W : Subring M.D) : M.D → Prop
  | zero : Away M S J W 0
  | term {x : M.D} {g : G} : x ∈ W → g ∈ J → g ∉ S → Away M S J W (x * M.act g)
  | add {x y : M.D} : Away M S J W x → Away M S J W y → Away M S J W (x+y)

theorem Away.mono {W V : Subring M.D} (h : Away M S J W x) (le : W ≤ V) :
    Away M S J V x := by
  induction h with
  | zero => exact .zero
  | term hx hj hs => exact .term (le hx) hj hs
  | add _ _ a b => exact .add a b

theorem eventual_outside (ho : Outside M.act S x) :
    Eventually R S (fun W => Away M S ⊤ W x) := by
  induction ho with
  | zero => exact fun {N} h F => ⟨N,h,F,le_rfl,.zero⟩
  | @term x g hx hg =>
    intro N h F
    obtain ⟨K,h',T,hle,hx'⟩ := eventual R S hx h F
    exact ⟨K,h',T,hle,.term hx' (Subgroup.mem_top _) hg⟩
  | add _ _ ih ik =>
    intro N h F
    obtain ⟨K,h',T,hle,hx⟩ := ih h F
    obtain ⟨L,h'',U,hle',hy⟩ := ik h' T
    exact ⟨L,h'',U,hle.trans hle',.add (Away.mono _ hx hle') hy⟩

end Parafree.Fractions.Linnell

end
