module

public import Parafree.HmlFramedAnnuli
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Convex neighborhoods and the complex disk of radius two
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem convex_basis {C : Set E} (hc : Convex ℝ C) : LocalBasis ↥C := by
  intro x O hO
  obtain ⟨d,hd,ho⟩ := Metric.mem_nhds_iff.mp hO
  let A := Metric.ball x d
  have he : Subtype.val '' A = Metric.ball x.val d ∩ C := by
    change Subtype.val '' ((Subtype.val : ↥C → E) ⁻¹' Metric.ball x.val d) = _
    rw [image_preimage_eq_inter_range,Subtype.range_val]
  have : ContractibleSpace ↥(Metric.ball x.val d ∩ C) :=
    ((convex_ball _ _).inter hc).contractibleSpace ⟨x.val,mem_ball_self hd,x.property⟩
  exact ⟨A,Metric.ball_mem_nhds x hd,ho,((IsEmbedding.subtypeVal.homeomorphImage A).trans
    (Homeomorph.setCongr he)).contractibleSpace⟩

abbrev Width := ↥(Icc (1 : ℝ) 2)

theorem width_contractible : ContractibleSpace Width :=
  (convex_Icc (1 : ℝ) 2).contractibleSpace ⟨1,le_rfl,by norm_num⟩

def planeRadii : Radii ℂ where
  hole := ball 0 1
  buffer := closedBall 0 1
  disk := closedBall 0 2
  small := isOpen_ball
  middle := isCompact_closedBall _ _
  large := isCompact_closedBall _ _
  nested := ball_subset_closedBall
  inside := (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)).trans
    (interior_maximal ball_subset_closedBall isOpen_ball)

abbrev RingBand := ↥(planeRadii.disk \ planeRadii.hole)

theorem band_iff (z : ℂ) :
    z ∈ planeRadii.disk \ planeRadii.hole ↔ ‖z‖ ∈ Icc (1 : ℝ) 2 := by
  change z ∈ closedBall (0 : ℂ) 2 \ ball 0 1 ↔ _
  simp only [Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt,mem_Icc,and_comm]

theorem band_bounds (z : RingBand) : 1 ≤ ‖z.val‖ ∧ ‖z.val‖ ≤ 2 :=
  (band_iff _).mp z.property

theorem pos_band (z : RingBand) : 0 < ‖z.val‖ :=
  zero_lt_one.trans_le (band_bounds z).1

end Parafree.Pro.Homology.Transport

end

