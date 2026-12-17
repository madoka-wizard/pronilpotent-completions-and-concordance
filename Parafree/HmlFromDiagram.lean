module

public import Parafree.HmlGeometricConverse

/-!
# Vanishing, the decision procedure and Orr's invariant with only the input diagram marked
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised Orr

namespace CircleLink

open Multiplicative

variable {m : ℕ} {D : Diagram (Fin m)} (C : RoundConcordance m)
    {x : Fin m → TorusCollar m} (M : Peripheral D (C.boundary 0) C.tube.low x)

include M in
theorem preferred_deep (h : Deep C.low.frame) (i : Fin m) :
    D.presentation.longitude i ∈ Revised.residual _ := by
  obtain ⟨k,hk⟩ := lower_parallel C h (x i)
  rw [← M.change_parallel] at hk
  have hd := (residual_equiv (M.readAt i) _).mpr hk
  have hc := (Revised.residual_comm _).trans (Abelianization.commutator_subset_ker
    (colour D i)) hd
  rw [MonoidHom.mem_ker,colour_twist] at hc
  have hz : k - M.offset i = 0 := congrArg toAdd hc
  rw [hz,zpow_zero,mul_one] at hd
  exact hd

include M in
theorem theoremF_i_converse (h : Upper C) :
    D.presentation.Vanishing ∧ D.decideMilnor = true ∧
      ∀ hv : D.presentation.Vanishing, D.presentation.universalClass hv = 0 := by
  have hv := D.presentation.vanishing_iff.mpr (preferred_deep C M (theoremF_i_geometric C h))
  exact ⟨hv,D.decideMilnor_spec.mpr hv,D.universal_orr⟩

end CircleLink

end Parafree.Pro.Homology.Transport

end

