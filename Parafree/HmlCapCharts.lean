module

public import Parafree.HmlRadialSphere

/-!
# Two large closed caps with an overlap of positive width
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Metric

namespace Caps

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    (e : X ≃ₜ Skin (ℝ × E))

def level (x : X) : ℝ := (e x).val.1

def side (s : ℝ) := {x | -(1/2 : ℝ) ≤ s * level e x}

theorem level_continuous : Continuous (level e) :=
  (continuous_subtype_val.comp e.continuous).fst

theorem side_closed (s : ℝ) : IsClosed (side e s) :=
  isClosed_le continuous_const (continuous_const.mul (level_continuous e))

theorem side_cover (x : X) : side e 1 ∈ 𝓝 x ∨ side e (-1) ∈ 𝓝 x := by
  have ht (s : ℝ) (h : -(1/2 : ℝ) < s * level e x) : side e s ∈ 𝓝 x :=
    mem_of_superset ((isOpen_lt continuous_const
      (continuous_const.mul (level_continuous e))).mem_nhds h) fun y hy => (show -(1/2 : ℝ) ≤ s * level e y from le_of_lt hy)
  by_cases h : 0 ≤ level e x
  · exact Or.inl (ht 1 (by linarith))
  exact Or.inr (ht (-1) (by linarith))

theorem skin_equation (x : X) :
    max |level e x| ‖(e x).val.2‖ = 1 := by
  simpa only [Prod.norm_def,Real.norm_eq_abs,level] using mem_sphere_zero_iff_norm.mp (e x).property

variable {s : ℝ}

theorem side_bounds (hs : |s| = 1) (x : ↥(side e s)) :
    -(1/2 : ℝ) ≤ s * level e x.val ∧ s * level e x.val ≤ 1 ∧
    ‖(e x.val).val.2‖ ≤ 1 ∧ (s * level e x.val = 1 ∨ ‖(e x.val).val.2‖ = 1) := by
  have h := skin_equation e x.val
  rw [← show |s * level e x.val| = |level e x.val| from by rw [abs_mul,hs,one_mul]] at h
  have hl : -(1/2 : ℝ) ≤ s * level e x.val := x.property
  obtain ⟨ha,hb⟩ := max_le_iff.mp h.le
  refine ⟨hl,(le_abs_self _).trans ha,hb,?_⟩
  rcases le_total |s * level e x.val| ‖(e x.val).val.2‖ with h' | h'
  · exact Or.inr ((max_eq_right h').symm.trans h)
  left
  have he := (max_eq_left h').symm.trans h
  rcases le_total 0 (s * level e x.val) with hp | hp
  · rwa [abs_of_nonneg hp] at he
  rw [abs_of_nonpos hp] at he
  linarith

variable [NormedSpace ℝ E]

abbrev BigBall (E : Type) [NormedAddCommGroup E] := ↥(closedBall (0 : E) (5/2))

def flatCap (hs : |s| = 1) (x : ↥(side e s)) : BigBall E := by
  refine ⟨(2 - s * level e x.val) • (e x.val).val.2,mem_closedBall_zero_iff.mpr ?_⟩
  obtain ⟨hl,hu,hb,_⟩ := side_bounds e hs x
  rw [norm_smul,Real.norm_of_nonneg (by linarith)]
  exact (mul_le_of_le_one_right (by linarith) hb).trans (by linarith)

theorem cap_length (hs : |s| = 1) (x : ↥(side e s)) :
    max 1 ‖(flatCap e hs x).val‖ = 2 - s * level e x.val := by
  obtain ⟨hl,hu,hb,he⟩ := side_bounds e hs x
  change max 1 ‖(2 - s * level e x.val) • (e x.val).val.2‖ = _
  rw [norm_smul,Real.norm_of_nonneg (by linarith)]
  rcases he with he | he
  · rw [he,show (2:ℝ)-1 = 1 by norm_num,one_mul,max_eq_left hb]
  rw [he,mul_one,max_eq_right (by linarith)]

theorem flatCap_injective (hs : |s| = 1) : Function.Injective (flatCap e hs) := by
  intro x y h
  have hh := cap_length e hs x
  rw [h,cap_length] at hh
  have sn : s ≠ 0 := fun hz => by simp [hz] at hs
  have hw : level e x.val = level e y.val := mul_left_cancel₀ sn (by linarith)
  apply Subtype.ext
  apply e.injective
  refine Subtype.ext (Prod.ext hw ?_)
  have hc := congrArg Subtype.val h
  change (2 - s * level e x.val) • (e x.val).val.2 =
    (2 - s * level e y.val) • (e y.val).val.2 at hc
  rw [hw] at hc
  have hpos : 0 < 2 - s * level e y.val := by linarith [(side_bounds e hs y).2.1]
  have h' := congrArg (fun z : E => (2 - s * level e y.val)⁻¹ • z) hc
  simpa only [inv_smul_smul₀ hpos.ne'] using h'

end Caps

end Parafree.Pro.Homology.Transport

end

