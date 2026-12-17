module

public import Parafree.HmlCoverCompression

/-!
# An explicit relative radial homotopy on the handle disk
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing.Radial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


def factor (z : UnitDisk E) : ℝ := max ‖z.val‖ (1/2)

omit [NormedSpace ℝ E] in
theorem factor_pos (z : UnitDisk E) : 0 < factor z :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_right _ _)

omit [NormedSpace ℝ E] in
theorem factor_le (z : UnitDisk E) : factor z ≤ 1 :=
  max_le (mem_closedBall_zero_iff.mp z.property) (by norm_num)

def scale (z : UnitDisk E) (t : I) : ℝ := 1 + t.val * ((factor z)⁻¹ - 1)

omit [NormedSpace ℝ E] in
theorem scale_bounds (z : UnitDisk E) (t : I) : 1 ≤ scale z t ∧ scale z t ≤ (factor z)⁻¹ := by
  have hn : 0 ≤ (factor z)⁻¹ - 1 := sub_nonneg.mpr
    ((one_le_inv₀ (factor_pos z)).mpr (factor_le z))
  unfold scale
  exact ⟨le_add_of_nonneg_right (mul_nonneg t.property.1 hn),
    by linarith [mul_le_mul_of_nonneg_right t.property.2 hn]⟩

theorem scale_norm (z : UnitDisk E) (t : I) :
    ‖scale z t • z.val‖ = scale z t * ‖z.val‖ := by
  rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans (scale_bounds z t).1)]

def expand (z : UnitDisk E) (t : I) : UnitDisk E := ⟨scale z t • z.val,by
  apply mem_closedBall_zero_iff.mpr
  rw [scale_norm]
  exact (mul_le_mul (scale_bounds z t).2 (le_max_left _ _) (norm_nonneg _)
    (inv_nonneg.mpr (factor_pos z).le)).trans (inv_mul_cancel₀ (factor_pos z).ne').le⟩

theorem expand_continuous : Continuous (Function.uncurry (expand (E := E))) := by
  have hz : Continuous (fun p : UnitDisk E × I => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hd : Continuous (fun p : UnitDisk E × I => factor p.1) := hz.norm.max continuous_const
  have hh : Continuous (fun p : UnitDisk E × I => scale p.1 p.2) :=
    continuous_const.add ((continuous_subtype_val.comp continuous_snd).mul
      ((hd.inv₀ fun p => (factor_pos p.1).ne').sub continuous_const))
  exact (hh.smul hz).subtype_mk _

theorem at_start (z : UnitDisk E) : expand z 0 = z := by
  apply Subtype.ext
  change scale z 0 • _ = _
  simp [scale]

theorem fix_edge (u : Skin E) (t : I) : expand (rim u) t = rim u := by
  have hh : factor (rim u) = 1 := by
    change max ‖u.val‖ (1/2) = _
    rw [skin_norm,max_eq_left (by norm_num)]
  apply Subtype.ext
  change scale _ _ • _ = _
  simp [scale,hh]

theorem expand_end (z : UnitDisk E) (h : 1/2 ≤ ‖z.val‖) :
    ‖(expand z 1).val‖ = 1 := by
  rw [show (expand z 1).val = scale z 1 • z.val from rfl,scale_norm]
  have hh : factor z = ‖z.val‖ := max_eq_left h
  have he : scale z 1 = (factor z)⁻¹ := by simp [scale]
  rw [he,← hh,inv_mul_cancel₀ (factor_pos z).ne']

end Slicing.Radial

end Parafree.Pro.Homology.Transport

end

