module

public import Parafree.HmlRoundTheoremF

/-!
# Changing the point of comparison of two maps on the same domain
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval


namespace Handle

variable {A X Y : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]

theorem move_base (a : C(A,X)) (d : C(A,Y)) {x y : A} (r : Path x y)
    (e : FundamentalGroup X (a x) ≃* FundamentalGroup Y (d x))
    (he : e.toMonoidHom.comp (FundamentalGroup.map a x) = FundamentalGroup.map d x) :
    ∃ t : FundamentalGroup X (a y) ≃* FundamentalGroup Y (d y),
      t.toMonoidHom.comp (FundamentalGroup.map a y) = FundamentalGroup.map d y := by
  let u := shift (r.map a.continuous)
  let v := shift (r.map d.continuous)
  refine ⟨(u.symm.trans e).trans v, MonoidHom.ext fun g => ?_⟩
  obtain ⟨h,rfl⟩ := (shift r).surjective g
  change v (e (u.symm (FundamentalGroup.map a y (shift r h)))) =
    FundamentalGroup.map d y (shift r h)
  rw [← natural, ← natural]
  change v (e (u.symm (u _))) = v _
  rw [u.symm_apply_apply]
  exact congrArg v (DFunLike.congr_fun he h)

open Pieces

local instance : SimplyConnectedSpace (Skin Three) := round_simple 0

theorem sphere_at [CompactSpace X] [T2Space X] [ConnectedSpace X]
    (hx : LocalBasis X) (f : Chart Three Three X) (y : ↥(U f)) :
    ∃ t : FundamentalGroup X y.val ≃* FundamentalGroup (Result f) ((seam f).left y),
      t.toMonoidHom.comp (FundamentalGroup.map (valMap (U f)) y) =
        FundamentalGroup.map (seam f).enter y := by
  have h := old f hx (round_basis 1) (round_basis 1)
  have := isPathConnected_iff_pathConnectedSpace.mp h.pathU
  obtain ⟨z,hz⟩ := h.pathW.nonempty
  let o : ↥(U f ∩ V f) := ⟨z,hz⟩
  obtain ⟨e, he⟩ := sphere_operation hx f o
  exact move_base (valMap (U f)) (seam f).enter (PathConnectedSpace.somePath (u o) y) e he

end Handle

end Parafree.Pro.Homology.Transport

end

