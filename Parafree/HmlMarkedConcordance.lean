module

public import Parafree.HmlTopCochran

/-!
# The remaining realization statement in Theorem F(i)
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Orr

variable {m n : ℕ} {Y : Type} [TopologicalSpace Y]

/-- Two ends of a single topological tube carrying the preferred
peripheral classes in the same collar coordinates. -/
structure ConcordanceData (D : Diagram (Fin m)) (J : Diagram (Fin n))
    (P : Fin n → Prop) [DecidablePred P] (Y : Type) [TopologicalSpace Y] where
  U : Set (I × Y)
  V : Set (I × Y)
  F : Type
  [tf : TopologicalSpace F]
  tube : Tube U V F
  labels : Subtype P ≃ Fin m
  x : Fin m → F
  loop (i : Fin m) : Path (x i) (x i)
  bottom : Presented D (face Y 0 ∩ U) tube.low loop
  top : Presented (J.sublink P) (face Y 1 ∩ U) tube.high (x := x ∘ labels)
    (fun i => loop (labels i))

def MarkedSublink (D : Diagram (Fin m)) (Y : Type) [TopologicalSpace Y] : Prop :=
  ∃ (n : ℕ) (J : Diagram (Fin n)) (P : Fin n → Prop) (_ : DecidablePred P),
    J.HomologyBoundary ∧ Nonempty (ConcordanceData D J P Y)

variable [CompactSpace Y] [T2Space Y] {D : Diagram (Fin m)}

theorem MarkedSublink.vanishes (h : MarkedSublink D Y) :
    D.presentation.Vanishing := by
  obtain ⟨n,J,P,hd,hJ,⟨c⟩⟩ := h
  let := c.tf
  exact (concordance c.tube c.labels c.loop c.bottom c.top).mpr
    (J.sublink_vanishing P (J.boundary_vanishing hJ))

/-- The single geometric input still needed in this model is the
realization of the marked zero-surgery data by an exterior. -/
theorem theoremF_i_reduction (D : Diagram (Fin m))
    (realize : D.LevineData → MarkedSublink D Y) :
    (D.presentation.Vanishing ↔ MarkedSublink D Y) ∧
    (D.decideMilnor = true ↔ MarkedSublink D Y) ∧
    (MarkedSublink D Y → ∃ h : D.presentation.Vanishing,
      D.presentation.universalClass h = 0) := by
  have he : D.presentation.Vanishing ↔ MarkedSublink D Y :=
    ⟨realize ∘ D.theoremF_i_algebra.1.mp,MarkedSublink.vanishes⟩
  exact ⟨he,D.decideMilnor_spec.trans he,fun h => ⟨he.mpr h,D.universal_orr _⟩⟩

end Parafree.Pro.Homology.Transport

end

