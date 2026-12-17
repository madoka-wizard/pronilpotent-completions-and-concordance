module

public import Parafree.HmlNormalBasing

/-!
# The common region for a disjoint family of framed circles
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

namespace Handle

variable {X : Type} [TopologicalSpace X] {n : ℕ} (L : Family n X)

abbrev region := L.outside (radii Four)

theorem region_iff (z : X) : z ∈ region L ↔ ∀ i, z ∈ U (single L i) := by
  constructor
  · intro hz i h
    obtain ⟨_,hi⟩ := mem_iUnion.mp h
    exact hz (mem_iUnion.mpr ⟨i,hi⟩)
  intro h hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact h i (mem_iUnion.mpr ⟨(),hi⟩)

theorem parallel_in_region (w : Width × Round 3) (i : Fin n) (x : LoopSphere) :
    parallel (single L i) w x ∈ region L := by
  apply (L.in_outside (radii Four) i ((inward w).val,x)).mpr
  exact fun h => (not_lt.mpr w.1.property.1)
    ((inward_norm w).symm.trans_lt (mem_ball_zero_iff.mp h))

def copy (w : Width × Round 3) (i : Fin n) : C(LoopSphere,↥(region L)) :=
  ⟨fun x => ⟨_,parallel_in_region L w i x⟩,(parallel (single L i) w).continuous.subtype_mk _⟩

theorem placed (w : Width × Round 3) :
    Placed L (valMap (region L)) (copy L w) w :=
  ⟨fun k => (region_iff L k.val).mp k.property,fun _ => rfl⟩

theorem band_basis : LocalBasis (Band Four) :=
  (width_basis.prod (round_basis 2)).homeo shell

variable [T2Space X] [ConnectedSpace X]

theorem region_path (hx : LocalBasis X) : IsPathConnected (region L) := by
  have := loop_connected
  have := width_contractible
  have := round_path 2
  have : PathConnectedSpace ↥((radii Four).disk \ (radii Four).hole) :=
    shell.symm.surjective.pathConnectedSpace shell.symm.continuous
  have hu := L.local_outside (radii Four) hx loop_basis band_basis
  apply (L.pieces (radii Four)).exterior_path (L.cover (radii Four)) hu.charts
  intro i
  let e := L.rimHomeo (radii Four) i
  exact isPathConnected_iff_pathConnectedSpace.mpr
    (e.symm.surjective.pathConnectedSpace e.symm.continuous)

variable [CompactSpace X]

def initial (hx : LocalBasis X) : MarkedSpace ↥(region L) where
  space := X
  basis := hx
  mark := valMap (region L)

def operated (hx : LocalBasis X) (w : Width × Round 3) : MarkedSpace ↥(region L) :=
  finish n (initial L hx) L (copy L w) w (placed L w)

theorem retains (hx : LocalBasis X) (w : Width × Round 3) :
    IsEmbedding (operated L hx w).mark :=
  finish_embedding (initial L hx) L (copy L w) w (placed L w) IsEmbedding.subtypeVal

end Handle

end Parafree.Pro.Homology.Transport

end

