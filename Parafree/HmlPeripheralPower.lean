module

public import Parafree.HmlGeometricEpiKernel

/-!
# A degree-one longitude killed by every nilpotent quotient
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised Orr

namespace CircleLink

open Multiplicative

variable {m : ℕ} {G : Type} [Group G] (j : FreeGroup (Fin m) →* G)
    (hj : Acyclic.Full j) (u : G →* FreeGroup (Fin m)) (hu : Function.Surjective u)

include hj hu in
theorem primitive_meridian (i : Fin m) :
    ∃ f : FreeGroup (Fin m) →* Turns, f (u (j (FreeGroup.of i))) = ofAdd 1 := by
  let e := MulEquiv.ofBijective _ (abelian_free j hj u hu).2
  let w : FreeGroup (Fin m) →* Turns := FreeGroup.lift fun _ => ofAdd 1
  refine ⟨(Abelianization.lift w).comp (e.symm.toMonoidHom.comp Abelianization.of),?_⟩
  change Abelianization.lift w (e.symm (e (Abelianization.of (FreeGroup.of i)))) = _
  rw [e.symm_apply_apply,Abelianization.lift_apply_of]
  exact FreeGroup.lift_apply_of

include hj hu in
theorem corrected_parallel (i : Fin m) (v : G) (h : Commute (j (FreeGroup.of i)) v) :
    ∃ k : ℤ, v * j (FreeGroup.of i) ^ k ∈ Revised.residual G := by
  obtain ⟨f,hf⟩ := primitive_meridian j hj u hu i
  let k := -(f (u v)).toAdd
  refine ⟨k,?_⟩
  rw [← free_kernel j hj u hu,MonoidHom.mem_ker]
  have hx : f (u (j (FreeGroup.of i))) ≠ 1 := by
    rw [hf]
    exact fun h => one_ne_zero (congrArg toAdd h : (1 : ℤ) = 0)
  have hm : u (j (FreeGroup.of i)) ≠ 1 := fun h => hx (by rw [h,map_one])
  have hp : IsParafree (FreeGroup (Fin m)) m := Fibre.equiv_parafree (MulEquiv.refl _)
  apply Diagram.cyclic_detection (hp.cyclic_centralizers _ hm)
    ((h.mul_right ((Commute.refl _).zpow_right k)).map u) f hx
  apply toAdd.injective
  rw [map_mul,map_mul,map_zpow,map_zpow,hf,toAdd_mul,toAdd_zpow,toAdd_ofAdd,
    zsmul_eq_mul,Int.cast_id,mul_one,toAdd_one]
  exact add_neg_cancel _

end CircleLink

end Parafree.Pro.Homology.Transport

end

