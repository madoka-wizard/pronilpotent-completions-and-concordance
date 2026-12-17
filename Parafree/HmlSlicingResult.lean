module

public import Parafree.HmlProjectionAll

/-!
# A single family of slicing balls and the inclusion on all fundamental groups
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing


variable {m : ℕ} {L : SphereLink m} {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [PathConnectedSpace X]

def AllPoints (L : SphereLink m) : Prop :=
  ∃ B : Slice L, ∀ o : Outside L,
    Projects B.includeExterior o ∧ Function.Surjective (FundamentalGroup.map B.includeExterior o) ∧
    (FundamentalGroup.map B.includeExterior o).ker = Revised.residual (FundamentalGroup (Outside L) o) ∧
    Orr.Stages (FundamentalGroup.map B.includeExterior o)

omit [CompactSpace X] [PathConnectedSpace X] in
theorem all_points {o : Outside L} (h : TopologicalConclusion L o) : AllPoints L := by
  obtain ⟨B,hp,_⟩ := h
  have : PathConnectedSpace (Outside L) :=
    isPathConnected_iff_pathConnectedSpace.mp (SphereLink.connected L)
  refine ⟨B,fun z => ?_⟩
  have hh := hp.at_path (PathConnectedSpace.somePath o z)
  exact ⟨hh,hh.data⟩

def zeroIn : C(Outside L,Zero L) :=
  ⟨(surgery L).left,(surgery L).emb_left.continuous⟩

/-- Conclusions for the space built by the handle attachments. The
simple connectivity and the exterior calculation do not require
recognition of a five-ball. -/
def Computed (F : Filling L X) (o : Outside L) : Prop :=
  CompactSpace F.Total ∧ T2Space F.Total ∧ SimplyConnectedSpace F.Total ∧
  IsClosedEmbedding F.boundary ∧
  (∀ i, IsClosedEmbedding (F.cocore i)) ∧
  (∀ i j, i ≠ j → Disjoint (range (F.cocore i)) (range (F.cocore j))) ∧
  (∀ i v, F.cocore i (rim v) = F.boundary (SphereLink.component L i v)) ∧
  (∀ i v, F.cocore i v ∈ range F.boundary ↔ ‖v.val‖ = 1) ∧
  (∀ z, F.boundary z ∈ F.exterior ↔ z ∈ SphereLink.exterior L) ∧
  (∀ z, (F.inclusionMap z).val = F.boundary z.val) ∧
  Projects F.inclusionMap o ∧ (F.BallPair → AllPoints L)

theorem computed (F : Filling L X) {o : Outside L} (h : Projects F.edge o) :
    Computed F o := by
  exact ⟨F.compact,F.separated,F.simply_connected o h.data.1,F.boundary_closed,
    F.cocore_closed,fun _ _ h' => F.distinct h',F.parametrized,F.proper,
    F.boundary_preimage,F.inclusion_value,F.projects h,
    fun hb => all_points (F.theoremF_ii_of_pair h hb)⟩

theorem after_spheres {M N : MarkedSpace (Zero L)} (s : SphereTrace M N)
    (hb : IsEmbedding M.mark) {o : Outside L} (hp : Projects (M.mark.comp zeroIn) o) :
    ∃ he : IsEmbedding N.mark, Computed (L := L) (X := N.space) ⟨N.mark,he⟩ o := by
  have := N.basis.path
  obtain ⟨he,ht⟩ := s.precomposed hb zeroIn o hp
  exact ⟨he,computed _ ht⟩

end Slicing

end Parafree.Pro.Homology.Transport

end

