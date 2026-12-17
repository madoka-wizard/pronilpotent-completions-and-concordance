module

public import Parafree.HmlClosedGluing

/-!
# The quotient obtained by identifying two closed copies of a collar
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

structure Seam (A B C : Type) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    extends Gluing A B C where
  cover (z : C) : range a ∈ 𝓝 (a z) ∨ range b ∈ 𝓝 (b z)

end Parafree.Pro.Homology.Transport

end

