module

public import Parafree.HmlProductCoordinates

/-!
# Explicit open coordinates on the normal plane with a fixed cutoff radius
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

namespace Unknot


def shrink (z : ℂ) := (1 + ‖z‖)⁻¹ • z

theorem shrink_norm (z : ℂ) : ‖shrink z‖ = ‖z‖ / (1 + ‖z‖) := by
  rw [shrink,norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]

theorem shrink_lt (z : ℂ) : ‖shrink z‖ < 1 := by
  rw [shrink_norm,div_lt_one (by positivity)]
  linarith

theorem half (z : ℂ) : ‖shrink z‖ < 1/2 ↔ ‖z‖ < 1 := by
  rw [shrink_norm,div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

def compress : ℂ ≃ₜ Filling.Small where
  toFun z := ⟨shrink z,mem_ball_zero_iff.mpr (shrink_lt z)⟩
  invFun y := (1 - ‖y.val‖)⁻¹ • y.val
  left_inv z := by
    have h : 1 - ‖shrink z‖ = (1 + ‖z‖)⁻¹ := by
      rw [shrink_norm,← one_div (1 + ‖z‖),sub_eq_iff_eq_add,← add_div]
      exact (div_self (by positivity : (1:ℝ) + ‖z‖ ≠ 0)).symm
    change (1 - ‖shrink z‖)⁻¹ • shrink z = z
    rw [h,inv_inv,shrink,smul_inv_smul₀ (by positivity)]
  right_inv y := by
    have hy : 0 < 1 - ‖y.val‖ := sub_pos.mpr (mem_ball_zero_iff.mp y.property)
    have h : 1 + ‖(1 - ‖y.val‖)⁻¹ • y.val‖ = (1 - ‖y.val‖)⁻¹ := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hy.le),← div_eq_inv_mul,
        ← one_div (1 - ‖y.val‖),← eq_sub_iff_add_eq,← sub_div,div_self hy.ne']
    apply Subtype.ext
    change shrink ((1 - ‖y.val‖)⁻¹ • y.val) = _
    rw [shrink,h,inv_inv,smul_inv_smul₀ hy.ne']
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.add continuous_id.norm).inv₀ (fun z => by
      change (1:ℝ) + ‖z‖ ≠ 0; positivity)).smul continuous_id
  continuous_invFun := by
    have h : Continuous (fun y : Filling.Small => y.val) := continuous_subtype_val
    exact ((continuous_const.sub h.norm).inv₀ fun y =>
      (sub_pos.mpr (mem_ball_zero_iff.mp y.property)).ne').smul h

def coord (z : ℂ) : D2 := inclusion ball_subset_closedBall (compress z)

theorem open_coord : IsOpenEmbedding coord :=
  (IsOpenEmbedding.inclusion ball_subset_closedBall (isOpen_ball.preimage
    continuous_subtype_val)).comp compress.isOpenEmbedding

theorem coord_range (p : D2) : p ∈ range coord ↔ ‖p.val‖ < 1 := by
  constructor
  · rintro ⟨z,rfl⟩
    exact shrink_lt z
  intro h
  obtain ⟨z,hz⟩ := compress.surjective ⟨p.val,mem_ball_zero_iff.mpr h⟩
  exact ⟨z,Subtype.ext (congrArg (fun a : Filling.Small => a.val) hz)⟩

end Unknot

end Slicing

end Parafree.Pro.Homology.Transport

end

