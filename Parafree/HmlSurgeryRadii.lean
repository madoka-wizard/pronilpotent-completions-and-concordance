module

public import Parafree.HmlSeamPieces

/-!
# Radial coordinates and reversal of the collar in any real dimension
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Metric

namespace Handle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Disk (E : Type) [NormedAddCommGroup E] := ↥(closedBall (0 : E) 2)

def radii (E : Type) [NormedAddCommGroup E] [ProperSpace E] : Radii E where
  hole := ball 0 1
  buffer := closedBall 0 1
  disk := closedBall 0 2
  small := isOpen_ball
  middle := isCompact_closedBall _ _
  large := isCompact_closedBall _ _
  nested := ball_subset_closedBall
  inside := (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)).trans
    ball_subset_interior_closedBall

abbrev Band (E : Type) [NormedAddCommGroup E] :=
  ↥(closedBall (0 : E) 2 \ ball 0 1)

omit [NormedSpace ℝ E] in
theorem band_mem (z : E) :
    z ∈ closedBall (0 : E) 2 \ ball 0 1 ↔ ‖z‖ ∈ Icc (1 : ℝ) 2 := by
  simp only [Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt,mem_Icc,and_comm]

omit [NormedSpace ℝ E] in
theorem band_pos (x : Band E) : 0 < ‖x.val‖ :=
  zero_lt_one.trans_le ((band_mem _).mp x.property).1

def shell : Band E ≃ₜ Width × Skin E where
  toFun z := (⟨‖z.val‖,(band_mem _).mp z.property⟩,⟨‖z.val‖⁻¹ • z.val,
    mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (band_pos z).ne'])⟩)
  invFun w := ⟨w.1.val • w.2.val,by
    apply (band_mem _).mpr
    rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans w.1.property.1),
      skin_norm,mul_one]
    exact w.1.property⟩
  left_inv z := Subtype.ext (smul_inv_smul₀ (band_pos z).ne' _)
  right_inv w := by
    have hp : 0 < w.1.val := zero_lt_one.trans_le w.1.property.1
    have he : ‖w.1.val • w.2.val‖ = w.1.val := by
      rw [norm_smul,Real.norm_of_nonneg hp.le,skin_norm,mul_one]
    refine Prod.ext (Subtype.ext he) (Subtype.ext ?_)
    change ‖w.1.val • w.2.val‖⁻¹ • w.1.val • w.2.val = _
    rw [he,inv_smul_smul₀ hp.ne']
  continuous_toFun := by
    have h : Continuous (fun z : Band E => z.val) := continuous_subtype_val
    exact (h.norm.subtype_mk _).prodMk
      (((h.norm.inv₀ fun z => (band_pos z).ne').smul h).subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)

def inward (w : Width × Skin E) : Disk E :=
  ⟨(shell.symm w).val,(shell.symm w).property.1⟩

theorem inward_continuous : Continuous (inward (E := E)) :=
  (continuous_subtype_val.comp shell.symm.continuous).subtype_mk _

theorem inward_inj : Function.Injective (inward (E := E)) :=
  fun _ _ h => shell.symm.injective (Subtype.ext (congrArg (fun z : Disk E => z.val) h))

theorem inward_norm (w : Width × Skin E) : ‖(inward w).val‖ = w.1.val :=
  congrArg (fun z : Width × Skin E => z.1.val) (shell.apply_symm_apply w)

theorem inward_range (x : Disk E) (hx : 1 ≤ ‖x.val‖) : x ∈ range inward := by
  let y : Band E := ⟨x.val,x.property,fun h => (not_lt.mpr hx) (mem_ball_zero_iff.mp h)⟩
  exact ⟨shell y,Subtype.ext (congrArg (fun z : Band E => z.val) (shell.symm_apply_apply y))⟩

theorem disk_basis : LocalBasis (Disk E) := by
  exact convex_basis (convex_closedBall (0 : E) 2)

theorem disk_contractible : ContractibleSpace (Disk E) :=
  (convex_closedBall (0 : E) 2).contractibleSpace ⟨0,mem_closedBall_self (by norm_num)⟩

theorem width_basis : LocalBasis Width := convex_basis (convex_Icc (1 : ℝ) 2)

end Handle

end Parafree.Pro.Homology.Transport

end

