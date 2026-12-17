module

public import Parafree.HmlSphereTrace

/-!
# Recognizing the canonical projection on a marked exterior
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval


open Revised

variable {K X Y : Type} [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace Y]

def Projects (f : C(K,X)) (o : K) : Prop :=
  ∃ e : FundamentalGroup X (f o) ≃* red (FundamentalGroup K o),
    e.toMonoidHom.comp (FundamentalGroup.map f o) = reduceGroup _

namespace Projects

variable {f : C(K,X)} {o : K} (h : Projects f o)

include h in
theorem transfer (g : C(K,Y))
    (e : FundamentalGroup X (f o) ≃* FundamentalGroup Y (g o))
    (he : e.toMonoidHom.comp (FundamentalGroup.map f o) = FundamentalGroup.map g o) :
    Projects g o := by
  obtain ⟨t,ht⟩ := h
  refine ⟨e.symm.trans t,MonoidHom.ext fun a => ?_⟩
  change t (e.symm (FundamentalGroup.map g o a)) = _
  rw [← DFunLike.congr_fun he]
  change t (e.symm (e _)) = _
  rw [e.symm_apply_apply]
  exact DFunLike.congr_fun ht a

include h in
theorem post (b : C(X,Y)) (hb : Function.Bijective (FundamentalGroup.map b (f o))) :
    Projects (b.comp f) o :=
  h.transfer _ (MulEquiv.ofBijective _ hb) (pi_comp f b o).symm

include h in
theorem data :
    Function.Surjective (FundamentalGroup.map f o) ∧
    (FundamentalGroup.map f o).ker = Revised.residual (FundamentalGroup K o) ∧
    Orr.Stages (FundamentalGroup.map f o) := by
  obtain ⟨e,he⟩ := h
  exact (SphereFilling.exterior_map (FundamentalGroup.map f o) _ e (MulEquiv.refl _)
    (MulEquiv.refl _) (DFunLike.congr_fun he) (fun _ => rfl)).2

end Projects

namespace Handle

def remark (M : MarkedSpace X) (b : C(K,X)) : MarkedSpace K where
  space := M.space
  compact := M.compact
  hausdorff := M.hausdorff
  connected := M.connected
  basis := M.basis
  mark := M.mark.comp b

theorem SphereTrace.projects {M N : MarkedSpace K} {o : K} (h : SphereTrace M N)
    (hb : IsEmbedding M.mark) (hp : Projects M.mark o) :
    IsEmbedding N.mark ∧ Projects N.mark o := by
  obtain ⟨hi,e,he⟩ := h.relative hb o
  exact ⟨hi,hp.transfer _ e he⟩

end Handle

end Parafree.Pro.Homology.Transport

end

