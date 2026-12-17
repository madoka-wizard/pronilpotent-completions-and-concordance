module

public import Parafree.HmlCapCharts

/-!
# The inverse radial coordinates of a cap and the closed equatorial belt
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Metric

namespace Caps

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : X ≃ₜ Skin (ℝ × E)) {s : ℝ}

theorem flatCap_surjective (hs : |s| = 1) : Function.Surjective (flatCap e hs) := by
  intro y
  let r := max 1 ‖y.val‖
  have lo : 1 ≤ r := le_max_left _ _
  have hi : r ≤ 5/2 := max_le (by norm_num) (mem_closedBall_zero_iff.mp y.property)
  have hr := zero_lt_one.trans_le lo
  have hs' : s * s = 1 := by
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h] at hs
      rw [hs,one_mul]
    rw [abs_of_nonpos h] at hs
    rw [show s = -1 by linarith]
    norm_num
  have ht : (s * (2-r),r⁻¹ • y.val) ∈ sphere (0 : ℝ × E) 1 := by
    rw [mem_sphere_zero_iff_norm,Prod.norm_def]
    simp only [Real.norm_eq_abs,abs_mul,hs,one_mul,norm_smul,abs_of_pos (inv_pos.mpr hr)]
    by_cases h : ‖y.val‖ ≤ 1
    · rw [show r = 1 from max_eq_left h,inv_one,one_mul,show (2:ℝ) - 1 = 1 by norm_num,
        abs_one,max_eq_left h]
    have hu : |2 - r| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hy : r = ‖y.val‖ := max_eq_right (le_of_not_ge h)
    rw [← hy,inv_mul_cancel₀ hr.ne',max_eq_right hu]
  let z : Skin (ℝ × E) := ⟨_,ht⟩
  have he : s * level e (e.symm z) = 2-r := by
    rw [level,e.apply_symm_apply]
    change s * (s * (2-r)) = _
    rw [← mul_assoc,hs',one_mul]
  have ha : e.symm z ∈ side e s := by
    change -(1/2 : ℝ) ≤ _
    rw [he]
    linarith
  refine ⟨⟨e.symm z,ha⟩,Subtype.ext ?_⟩
  change (2 - s * level e (e.symm z)) • (e (e.symm z)).val.2 = y.val
  rw [he,e.apply_symm_apply,sub_sub_cancel]
  exact smul_inv_smul₀ hr.ne' _

def ballChart [CompactSpace X] (hs : |s| = 1) : ↥(side e s) ≃ₜ BigBall E := by
  have : CompactSpace ↥(side e s) := isCompact_iff_compactSpace.mp (side_closed e s).isCompact
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    ⟨flatCap_injective e hs,flatCap_surjective e hs⟩)
  change Continuous (flatCap e hs)
  have hh := (level_continuous e).comp (continuous_subtype_val (p := (· ∈ side e s)))
  exact ((continuous_const.sub (continuous_const.mul hh)).smul
    (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).snd).subtype_mk _

abbrev Belt := ↥(Icc (-(1/2) : ℝ) (1/2))

theorem belt_contractible : ContractibleSpace Belt :=
  (convex_Icc (-(1/2) : ℝ) (1/2)).contractibleSpace ⟨0,by norm_num,by norm_num⟩

omit [NormedSpace ℝ E] in
theorem belt_mem (x : X) :
    x ∈ side e 1 ∩ side e (-1) ↔ level e x ∈ Icc (-(1/2) : ℝ) (1/2) := by
  change -((1:ℝ)/2) ≤ 1 * level e x ∧ -((1:ℝ)/2) ≤ -1 * level e x ↔
    -((1:ℝ)/2) ≤ level e x ∧ level e x ≤ 1/2
  rw [one_mul,neg_one_mul,neg_le_neg_iff]

omit [NormedSpace ℝ E] in
theorem belt_norm (x : ↥(side e 1 ∩ side e (-1))) : ‖(e x.val).val.2‖ = 1 := by
  have h := (belt_mem e x.val).mp x.property
  have hl : |level e x.val| ≤ 1/2 := abs_le.mpr h
  have he := skin_equation e x.val
  rcases le_total |level e x.val| ‖(e x.val).val.2‖ with h' | h'
  · exact (max_eq_right h').symm.trans he
  rw [max_eq_left h'] at he
  linarith

end Caps

end Parafree.Pro.Homology.Transport

end

