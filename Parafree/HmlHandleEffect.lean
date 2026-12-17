module

public import Parafree.HmlSeamKernel

/-!
# Effect of the constructed topological surgery on the actual common exterior
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

namespace Handle

open Pieces

variable {E N X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [ProperSpace N] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (f : Chart E N X)

abbrev Result := (seam f).Space

theorem compact_result : CompactSpace (Result f) := by
  have : CompactSpace ↥(U f) := isCompact_iff_compactSpace.mp (f.closed_outside (radii N)).isCompact
  infer_instance

theorem separated_result : T2Space (Result f) := (seam f).hausdorff

theorem result_basis (hx : LocalBasis X) (he : LocalBasis (Skin E)) (hn : LocalBasis (Skin N)) :
    LocalBasis (Result f) :=
  (seam f).basis (old_basis f hx he hn) (disk_basis.prod hn)

variable [ConnectedSpace X] [PathConnectedSpace (Skin E)] [SimplyConnectedSpace (Skin N)]
    (hx : LocalBasis X) (he : LocalBasis (Skin E)) (hn : LocalBasis (Skin N))
    (o : ↥(U f ∩ V f))

include hx he hn in
theorem fresh : Pieces (seam f).L (seam f).R := by
  have h := old f hx he hn
  have := compact_cut f
  have := isPathConnected_iff_pathConnectedSpace.mp h.pathU
  have := isPathConnected_iff_pathConnectedSpace.mp h.pathW
  have := disk_contractible (E := E)
  exact (seam f).pieces (old_basis f hx he hn) (disk_basis.prod hn) (overlap_basis f he hn)

include hx he hn in
theorem result_path : PathConnectedSpace (Result f) := by
  have ht := fresh f hx he hn
  have hh : (seam f).L ∪ (seam f).R = univ := eq_univ_of_forall (seam f).cases
  exact pathConnectedSpace_iff_univ.mpr
    (hh ▸ ht.pathU.union ht.pathV ht.pathW.nonempty)

def keep : FundamentalGroup ↥(U f) (u o) ≃* FundamentalGroup X o.val :=
  MulEquiv.ofBijective (j o) ((old f hx he hn).unchanged o
    ((cut f inferInstance).bijective o))

def mapOnGroup : FundamentalGroup X o.val →*
    FundamentalGroup (Result f) ((seam f).left (u o)) :=
  (FundamentalGroup.map (seam f).enter (u o)).comp (keep f hx he hn o).symm.toMonoidHom

theorem common (g : FundamentalGroup ↥(U f) (u o)) :
    mapOnGroup f hx he hn o (j o g) = FundamentalGroup.map (seam f).enter (u o) g := by
  change FundamentalGroup.map (seam f).enter (u o)
    ((keep f hx he hn o).symm (keep f hx he hn o g)) = _
  rw [MulEquiv.symm_apply_apply]

theorem kills_overlap : KillsExactly (mapOnGroup f hx he hn o)
    (range ((j o).comp (i o))) := by
  have : CompactSpace ↥(U f) := isCompact_iff_compactSpace.mp (f.closed_outside (radii N)).isCompact
  have := compact_cut f
  have := disk_contractible (E := E)
  have hs : TrivialPi (Disk E × Skin N) :=
    trivial_product (Homeomorph.refl _) (contractible_pi _) (simple_pi _)
  have h := (seam f).attach o (fresh f hx he hn) hs
  have ht := h.precompose (keep f hx he hn o).symm
  have heq : range ((j o).comp (i o)) =
      (keep f hx he hn o).symm.symm '' range (FundamentalGroup.map (seam f).seamMap o) := by
    erw [← range_comp]
    rfl
  erw [heq]
  exact ht

end Handle

end Parafree.Pro.Homology.Transport

end

