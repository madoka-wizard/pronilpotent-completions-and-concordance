module

public import Parafree.HmlRoundCaps

/-!
# Cochran's group hypotheses for framed two-spheres in the standard four-sphere
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised CategoryTheory CategoryTheory.Limits

/-- The open normal coordinates themselves determine the embedded link.
No assumption about the exterior or its group is made. -/
abbrev SphereLink (m : ℕ) := Framing (Fin m) (Round 2) ℂ (Round 4)

namespace SphereLink

variable {m : ℕ} (L : SphereLink m)

def component (i : Fin m) : Round 2 → Round 4 := fun z => L.e i (0,z)

theorem embedded (i : Fin m) : IsEmbedding (component L i) := by
  have hc : Continuous (fun z : Round 2 => ((0:ℂ),z)) := continuous_const.prodMk continuous_id
  exact ((L.chart i).continuous.comp hc).isClosedEmbedding
    (fun _ _ he => congrArg Prod.snd ((L.chart i).injective he)) |>.isEmbedding

theorem disjoint {i j : Fin m} (h : i ≠ j) :
    Disjoint (range (component L i)) (range (component L j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,rfl⟩ ⟨w,hw⟩
  exact h (L.separate hw.symm)

abbrev exterior := L.outside planeRadii

def tubes : Tubular (exterior L) (L.total planeRadii) (Width × Round 2) m := by
  have := round_simple 0
  have := round_path 3
  have := width_contractible
  exact L.tubular planeRadii (roundCaps 1) (round_basis 3) (round_basis 1)
    closed_disk_basis closed_disk_contractible annular_basis radialCoords

theorem connected : IsPathConnected (exterior L) := (tubes L).path

theorem local_basis : LocalBasis ↥(exterior L) := (tubes L).charts

def fill (o : exterior L) : Filled (exterior L) (L.total planeRadii) (Fin m) := by
  have := round_simple 0
  have := width_contractible
  have : SimplyConnectedSpace (Width × Round 2) := product_simple
  exact (tubes L).filling o

theorem theoremF_ii_group (o : exterior L) :
    Group.FG (FundamentalGroup ↥(exterior L) o) ∧
    Subgroup.normalClosure (range (fill L o).meridian) = ⊤ ∧
    IsIso (Orr.inducedH (fill L o).free 1) ∧
    IsZero (Surface.second ℤ (FundamentalGroup ↥(exterior L) o)) ∧
    Orr.Stages (fill L o).free ∧ SphereFilling.CochranData (fill L o).meridian ∧
    ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [PathConnectedSpace Y]
      (y : Y) (_ : LocalBasis Y)
      (q : FundamentalGroup Y y →* red (FundamentalGroup ↥(exterior L) o))
      (b : FundamentalGroup ↥(exterior L) o →* FundamentalGroup Y y),
      q.comp b = reduceGroup _ → Controlled y q b := by
  have := round_simple 0
  have := width_contractible
  have : SimplyConnectedSpace (Width × Round 2) := product_simple
  exact (tubes L).theoremF_ii_from_tubes o

end SphereLink

end Parafree.Pro.Homology.Transport

end

