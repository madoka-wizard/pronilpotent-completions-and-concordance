module

public import Parafree.CoherentBand
import Lean.Elab.Tactic.Omega

/-!
# A multiplicative relation on the increasing union
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

variable {α : G ≃* G} {Y B : Finset G}

variable {D₀ : Subgroup G} {n : ℕ}

variable {f g : G → D} {a d : D} {m : ℕ}

/-- A value forced by every sufficiently large finite interval. -/
def Positive (α : G ≃* G) (U : Subgroup G) (f : G → D) (a : D) (x : G) (d : D) : Prop :=
  ∃ n : ℕ, x ∈ band α U n ∧ ∀ l ≥ n, ∀ g, Compatible α U f a l g → g x = d

namespace Positive

variable {b : D}

theorem base (hx : x ∈ U) : Positive α U f a x (f x) :=
  ⟨0,hx,fun _ _ _ hg => hg.base x hx⟩

theorem one : Positive α U f a 1 1 :=
  ⟨0,U.one_mem,fun _ _ _ hg => hg.law.one⟩

theorem mul (hx : Positive α U f a x d) (hy : Positive α U f a y b) :
    Positive α U f a (x*y) (d*b) := by
  obtain ⟨i,hi,hx'⟩ := hx
  obtain ⟨j,hj,hy'⟩ := hy
  refine ⟨max i j,(band α U _).mul_mem
    (band_mono _ _ (le_max_left _ _) hi) (band_mono _ _ (le_max_right _ _) hj),?_⟩
  intro l hl g hg
  have hh := max_le_iff.mp hl
  rw [hg.law _ (band_mono _ _ (Nat.le_succ_of_le hh.1) hi) _
    (band_mono _ _ (Nat.le_succ_of_le hh.2) hj),hx' l hh.1 g hg,hy' l hh.2 g hg]

theorem inv (hx : Positive α U f a x d) : Positive α U f a x⁻¹ d⁻¹ := by
  obtain ⟨i,hi,hx'⟩ := hx
  refine ⟨i,(band α U _).inv_mem hi,?_⟩
  intro l hl g hg
  rw [hg.law.inv (band_mono _ _ (Nat.le_succ_of_le hl) hi),hx' l hl g hg]

theorem shift (hx : Positive α U f a x d) :
    Positive α U f a (α x) (a*d*a⁻¹) := by
  obtain ⟨i,hi,hx'⟩ := hx
  refine ⟨i+1,step_in α hi,?_⟩
  intro l hl g hg
  have hi' : i ≤ l := by omega
  rw [hg.shift _ (band_mono _ _ hi' hi),hx' l hi' g hg]

theorem identity (hn : ∀ l, ∃ g, Compatible α U f a l g)
    (hx : Positive α U f a 1 d) : d = 1 := by
  obtain ⟨i,_,h⟩ := hx
  obtain ⟨g,hg⟩ := hn i
  exact (h i le_rfl g hg).symm.trans hg.law.one

end Positive

end Parafree.Coherence
