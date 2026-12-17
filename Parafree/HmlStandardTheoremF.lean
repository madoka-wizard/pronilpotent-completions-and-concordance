module

public import Parafree.HmlExteriorInclusion

/-!
# An unconditional family in the standard ball, for every product parametrization
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

namespace Unknot


namespace ProductChart

variable (C : ProductChart)

theorem standard_map (o : Outside C.link) : Projects C.disk.includeExterior o := by
  obtain ⟨x,h,⟨e⟩⟩ := C.exact_inclusion
  have : PathConnectedSpace (Outside C.link) :=
    isPathConnected_iff_pathConnectedSpace.mp (SphereLink.connected _)
  exact (project_if_abelian _ x h e).at_path (PathConnectedSpace.somePath x o)

theorem standard_disk : AllPoints C.link :=
  ⟨C.disk,fun o => ⟨C.standard_map o,(C.standard_map o).data⟩⟩

theorem center_disk (i : Fin 1) (v : D3) : C.disk.disk i v = C.put (center ℂ,v) := by
  change C.put (coord 0,v) = _
  apply congrArg C.put
  refine Prod.ext (Subtype.ext ?_) rfl
  change (1 + ‖(0:ℂ)‖)⁻¹ • (0:ℂ) = 0
  exact smul_zero _

end ProductChart

/-- Existence in the standard B⁵ without a pair-recognition or bordism
hypothesis, for the single product sphere. -/
theorem theoremF_ii_unknot :
    ∃ L : SphereLink 1, ∃ B : Slice L,
      (∃ e : D2 × D3 ≃ₜ D5, ∀ i v, B.disk i v = e (center ℂ,v)) ∧
      ∀ o : Outside L, Projects B.includeExterior o ∧
        Function.Surjective (FundamentalGroup.map B.includeExterior o) ∧
        (FundamentalGroup.map B.includeExterior o).ker =
          Revised.residual (FundamentalGroup (Outside L) o) ∧
        Orr.Stages (FundamentalGroup.map B.includeExterior o) := by
  obtain ⟨C⟩ := chart_exists
  exact ⟨C.link,C.disk,⟨C.put,C.center_disk⟩,fun o => ⟨C.standard_map o,(C.standard_map o).data⟩⟩

end Unknot

end Slicing

end Parafree.Pro.Homology.Transport

end

