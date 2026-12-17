module

public import Parafree.SeriesCoefficient
import Lean.Elab.Tactic.Omega

/-!
# Testing integrality and inversion by normalized coefficients
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


variable {J : Subgroup G} {Γ : Type w} [AddCommGroup Γ]

open HahnSeries

attribute [local instance] Skew.division

variable [H.Normal] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

namespace Axis

variable (A : Axis σ H J Γ)

abbrev Fits (B : Coeff σ H) (x : D) : Prop :=
  (A.toLayer.grade B).Good (A.exp x)

variable {A} {B : Coeff σ H}

theorem fits_iff (A : Axis σ H J Γ) (B : Coeff σ H) (hx : x ∈ hull σ J) :
    A.Fits B x ↔ ∀ g ∈ J, A.take (x*σ g⁻¹) ∈ B.ring := by
  constructor
  · intro h g hg
    rw [A.norm_coeff hx hg]
    exact Layer.Hom.norm (L := A.toLayer) (A := B) (h _) hg
  intro h n
  by_cases hn : (A.exp x).coeff n = 0
  · exact Or.inl hn
  obtain ⟨g,hg,rfl⟩ := A.has_degree hx hn
  have he := h g hg
  rw [A.norm_coeff hx hg] at he
  exact Or.inr ⟨_,hg,rfl,he⟩

theorem fits_act (A : Axis σ H J Γ) (B : Coeff σ H) {g : G} (hg : g ∈ J) :
    A.Fits B (σ g) := by
  rw [Fits,A.act hg]
  have h := A.toLayer.special B hg B.ring.one_mem
  rw [one_mul] at h
  exact Skew.Grade.single _ h

theorem fits_scalar (A : Axis σ H J Γ) (h : x ∈ B.ring) :
    A.Fits B x := by
  rw [Fits,A.scalar (B.le h)]
  exact Skew.Grade.single _ (Or.inr ⟨1,J.one_mem,A.toLayer.one,
    by rw [inv_one,map_one,mul_one];exact h⟩)

theorem fits_mono {C : Coeff σ H} (h : B.ring ≤ C.ring)
    (hx : x ∈ hull σ J) (hB : A.Fits B x) : A.Fits C x :=
  (A.fits_iff C hx).mpr fun g hg => h ((A.fits_iff B hx).mp hB g hg)

theorem fits_conj [J.Normal] {s : G} (hs : A.Preserves s)
    (hx : x ∈ hull σ J) (hB : A.Fits B x) : A.Fits B (conj σ s x) := by
  intro n
  rw [A.coeff_conj hs hx]
  have h : A.toLayer.Hom B n ((A.exp x).coeff n) := hB n
  rcases h with h | ⟨g,hg,rfl,h⟩
  · exact Or.inl (by rw [h,_root_.map_zero])
  refine Or.inr ⟨s*g*s⁻¹,Subgroup.Normal.conj_mem inferInstance g hg s,hs _ hg,?_⟩
  have hh := B.stable s h
  rwa [_root_.map_mul,conj_act,show s*g⁻¹*s⁻¹ = (s*g*s⁻¹)⁻¹ by
    rw [mul_inv_rev,inv_inv,mul_inv_rev,mul_assoc]] at hh

theorem lead (A : Axis σ H J Γ) (hx : x ∈ hull σ J) (hn : x ≠ 0) :
    ∃ g ∈ J, A.deg g = (A.exp x).order ∧ A.take (x*σ g⁻¹) ≠ 0 := by
  have hh := leadingCoeff_ne_zero.mpr (mt (A.zero_iff hx).mp hn)
  rw [leadingCoeff_eq] at hh
  obtain ⟨g,hg,he⟩ := A.has_degree hx hh
  exact ⟨g,hg,he,by rw [A.norm_coeff hx hg,he];exact mul_ne_zero hh (act_ne_zero σ _)⟩

theorem fits_inv (hx : x ∈ hull σ J) (hn : x ≠ 0) (hB : A.Fits B x)
    {g : G} (hg : g ∈ J) (he : A.deg g = (A.exp x).order)
    (hu : (A.take (x*σ g⁻¹))⁻¹ ∈ B.ring) :
    A.Fits B x⁻¹ := by
  rw [Fits,A.inverse hx]
  apply Skew.Grade.Good.inverse hB (mt (A.zero_iff hx).mp hn)
  rw [leadingCoeff_eq,← he]
  rw [A.norm_coeff hx hg] at hu
  exact Layer.Hom.inv (L := A.toLayer) (A := B) hg hu

end Axis

end Parafree.Fractions
