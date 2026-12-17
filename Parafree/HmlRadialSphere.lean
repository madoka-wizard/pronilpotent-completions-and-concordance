module

public import Parafree.HmlPolarCoordinates

/-!
# Radial identification of unit spheres under real linear coordinate changes
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Metric

abbrev Skin (E : Type) [NormedAddCommGroup E] := ↥(sphere (0 : E) 1)

abbrev Round (n : ℕ) := Skin (EuclideanSpace ℝ (Fin (n + 1)))

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
theorem skin_norm (x : Skin E) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property

theorem radial_positive (u : E ≃L[ℝ] F) (x : Skin E) : 0 < ‖u x.val‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hx := u.injective (h.trans (map_zero u).symm)
  have he := skin_norm x
  rw [hx,norm_zero] at he
  exact zero_ne_one he

def radialMap (u : E ≃L[ℝ] F) (x : Skin E) : Skin F :=
  ⟨‖u x.val‖⁻¹ • u x.val,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (radial_positive u x).ne'])⟩

theorem radial_continuous (u : E ≃L[ℝ] F) : Continuous (radialMap u) := by
  have h : Continuous (fun x : Skin E => u x.val) := u.continuous.comp continuous_subtype_val
  exact ((h.norm.inv₀ fun x => (radial_positive u x).ne').smul h).subtype_mk _

theorem radial_left (u : E ≃L[ℝ] F) (x : Skin E) : radialMap u.symm (radialMap u x) = x := by
  apply Subtype.ext
  have hp := radial_positive u x
  change ‖u.symm (‖u x.val‖⁻¹ • u x.val)‖⁻¹ • u.symm (‖u x.val‖⁻¹ • u x.val) = x.val
  rw [map_smul,u.symm_apply_apply,norm_smul,skin_norm,mul_one,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_inv,smul_inv_smul₀ hp.ne']

def radialHomeo (u : E ≃L[ℝ] F) : Skin E ≃ₜ Skin F where
  toFun := radialMap u
  invFun := radialMap u.symm
  left_inv := radial_left u
  right_inv := radial_left u.symm
  continuous_toFun := radial_continuous u
  continuous_invFun := radial_continuous u.symm

def roundChart (n : ℕ) : Round (n+1) ≃ₜ Skin (ℝ × EuclideanSpace ℝ (Fin (n+1))) :=
  radialHomeo (ContinuousLinearEquiv.ofFinrankEq (by
    simp only [finrank_euclideanSpace,Fintype.card_fin,Module.finrank_prod,Module.finrank_self]
    omega))

def circleChart : MeridianCircle ≃ₜ Skin (ℝ × ℝ) :=
  (AddCircle.homeomorphCircle one_ne_zero).trans (radialHomeo Complex.equivRealProdCLM)

end Parafree.Pro.Homology.Transport

end

