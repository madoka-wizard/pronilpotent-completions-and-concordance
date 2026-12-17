module

public import Parafree.HmlCapBalls

/-!
# Equatorial coordinates and local contractibility of the whole sphere
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Metric

namespace Caps

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    (e : X ≃ₜ Skin (ℝ × E))

def beltChart : ↥(side e 1 ∩ side e (-1)) ≃ₜ Belt × Skin E where
  toFun x := (⟨level e x.val,(belt_mem e _).mp x.property⟩,
    ⟨(e x.val).val.2,mem_sphere_zero_iff_norm.mpr (belt_norm e x)⟩)
  invFun w := by
    have ha : (w.1.val,w.2.val) ∈ sphere (0 : ℝ × E) 1 := by
      rw [mem_sphere_zero_iff_norm,Prod.norm_def]
      change max ‖w.1.val‖ ‖w.2.val‖ = 1
      rw [Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp w.2.property]
      exact max_eq_right ((abs_le.mpr w.1.property).trans (by norm_num))
    let z : Skin (ℝ × E) := ⟨_,ha⟩
    refine ⟨e.symm z,(belt_mem e _).mpr ?_⟩
    rw [level,e.apply_symm_apply]
    exact w.1.property
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv w := by
    apply Prod.ext
    · apply Subtype.ext
      dsimp only [level]
      rw [e.apply_symm_apply]
    apply Subtype.ext
    dsimp only
    rw [e.apply_symm_apply]
  continuous_toFun := by
    exact (((level_continuous e).comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).snd.subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply e.symm.continuous.comp
    exact ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

variable [NormedSpace ℝ E] [CompactSpace X]

theorem side_basis {s : ℝ} (hs : |s| = 1) : LocalBasis ↥(side e s) :=
  (convex_basis (convex_closedBall (0 : E) (5/2))).homeo (ballChart e hs)

include e in
theorem sphere_basis : LocalBasis X := by
  intro x
  rcases side_cover e x with h | h
  · exact (side_basis e abs_one).at_set h
  exact (side_basis e (s := -1) (by norm_num)).at_set h

theorem side_contractible {s : ℝ} (hs : |s| = 1) : ContractibleSpace ↥(side e s) := by
  have : ContractibleSpace (BigBall E) :=
    (convex_closedBall (0 : E) (5/2)).contractibleSpace ⟨0,mem_closedBall_self (by norm_num)⟩
  exact (ballChart e hs).contractibleSpace

theorem sphere_pieces [PathConnectedSpace (Skin E)] (h : LocalBasis (Skin E)) :
    Pieces (side e 1) (side e (-1)) := by
  have hl := side_contractible e abs_one
  have hr := side_contractible e (s := -1) (by norm_num)
  have hb := belt_contractible
  have hd := beltChart e
  exact {
    left := side_closed e _
    right := side_closed e _
    cover := side_cover e
    pathU := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    pathV := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    pathW := isPathConnected_iff_pathConnectedSpace.mpr
      (hd.symm.surjective.pathConnectedSpace hd.symm.continuous)
    chartU := (side_basis e abs_one).charts
    chartV := (side_basis e (s := -1) (by norm_num)).charts
    chartW := (((convex_basis (convex_Icc (-(1/2) : ℝ) (1/2))).prod h).homeo hd).charts
    chartX := (sphere_basis e).charts }

end Caps

theorem circle_basis : LocalBasis MeridianCircle := Caps.sphere_basis circleChart

theorem annular_basis : LocalBasis RingBand := band_basis_of_circle circle_basis

theorem round_basis (n : ℕ) : LocalBasis (Round (n+1)) := Caps.sphere_basis (roundChart n)

end Parafree.Pro.Homology.Transport

end

