module

public import Parafree.HmlPlaneDisk

/-!
# The actual annular rim of a complex normal plane
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Metric

def direction (z : RingBand) : Circle :=
  ⟨‖z.val‖⁻¹ • z.val,by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (pos_band z).ne']⟩

def complexPolar : RingBand ≃ₜ Circle × Width where
  toFun z := (direction z,⟨‖z.val‖,band_bounds z⟩)
  invFun w := ⟨w.2.val • w.1.val,by
    apply (band_iff _).mpr
    rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans w.2.property.1),
      Circle.norm_coe,mul_one]
    exact w.2.property⟩
  left_inv z := Subtype.ext (smul_inv_smul₀ (pos_band z).ne' _)
  right_inv w := by
    have hp : 0 < w.2.val := zero_lt_one.trans_le w.2.property.1
    have he : ‖w.2.val • w.1.val‖ = w.2.val := by
      rw [norm_smul,Real.norm_of_nonneg hp.le,Circle.norm_coe,mul_one]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext he)
    change ‖w.2.val • w.1.val‖⁻¹ • w.2.val • w.1.val = _
    rw [he,inv_smul_smul₀ hp.ne']
  continuous_toFun := by
    have h : Continuous (fun z : RingBand => z.val) := continuous_subtype_val
    exact (((h.norm.inv₀ fun z => (pos_band z).ne').smul h).subtype_mk _).prodMk
      (h.norm.subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)

def radialCoords : RingBand ≃ₜ MeridianCircle × Width :=
  complexPolar.trans ((AddCircle.homeomorphCircle one_ne_zero).symm.prodCongr
    (Homeomorph.refl _))

theorem closed_disk_basis : LocalBasis ↥planeRadii.disk :=
  convex_basis (convex_closedBall (0 : ℂ) 2)

theorem closed_disk_contractible : ContractibleSpace ↥planeRadii.disk :=
  (convex_closedBall (0 : ℂ) 2).contractibleSpace ⟨0,mem_closedBall_self (by norm_num)⟩

theorem band_basis_of_circle (h : LocalBasis MeridianCircle) : LocalBasis RingBand :=
  (h.prod (convex_basis (convex_Icc (1 : ℝ) 2))).homeo radialCoords

end Parafree.Pro.Homology.Transport

end

