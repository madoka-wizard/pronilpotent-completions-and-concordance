module

public import Parafree.HmlAnnulusCriterion

/-!
# The geometric converse in Theorem F(i) for framed links in the three-sphere
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised Orr

namespace CircleLink

open Handle Multiplicative

variable {m : ℕ} (C : RoundConcordance m)

/-- Only the upper end enters this condition. No diagram or group
identification is required for it or for the containing link. -/
def Upper : Prop :=
  ∃ (n : ℕ) (J : CircleLink n), HomologyBoundary J ∧ Nonempty (Sublink C.high.frame J)

theorem theoremF_i_geometric (h : Upper C) : Deep C.low.frame := by
  obtain ⟨n,J,hJ,⟨s⟩⟩ := h
  exact (invariant C).mpr (s.of_hbl hJ)

theorem lower_parallel (h : Deep C.low.frame) (x : TorusCollar m) :
    ∃ k, FundamentalGroup.map C.tube.low x (x.parallel k) ∈ Revised.residual _ := by
  rcases x with ⟨i,w,t⟩
  let z : LoopSphere := ⟨1,mem_sphere_zero_iff_norm.mpr norm_one⟩
  obtain ⟨a,ha,hl⟩ := h i (t,z)
  let b := FundamentalGroup.map (tag i) (t,z) a
  have hb := (low_wall C i (t,z) a).mpr hl
  obtain ⟨p⟩ := relocate i z w t
  have hd := (move_degree i z w t p b).trans (tagged_degree i _ a ha)
  obtain ⟨k,hk⟩ := TorusCollar.of_degree_one _ (shift p b) hd
  refine ⟨k,?_⟩
  rw [hk,← natural]
  exact (residual_equiv _ _).mp hb

end CircleLink

end Parafree.Pro.Homology.Transport

end

