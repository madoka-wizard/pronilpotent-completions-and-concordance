module

public import Parafree.Displacement
public import Mathlib.Algebra.Module.Projective
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Projectivity of the ideal of a free subgroup

The universal derivation can be specified on a free basis. The proof
uses the graph of a derivation in a semidirect product, and applies to
bases of arbitrary cardinality.
-/

@[expose] public section

noncomputable section

namespace Parafree.Relative

universe u v w

open scoped MonoidAlgebra

variable (k : Type v) [CommRing k] {G : Type u} [Group G] (L : Subgroup G)
  (M : Type w) [AddCommGroup M] [Module k[G] M]

def unitsAction : L →* MulAut (Multiplicative M) := by
  let act (x : L) : MulAut (Multiplicative M) :=
    { toFun := fun a => Multiplicative.ofAdd (unitVec k x.val • a.toAdd)
      invFun := fun a => Multiplicative.ofAdd (unitVec k x.val⁻¹ • a.toAdd)
      left_inv := by
        intro a
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, ← mul_smul, ← unitVec_mul, inv_mul_cancel,
          unitVec_one, one_smul]
      right_inv := by
        intro a
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, ← mul_smul, ← unitVec_mul, mul_inv_cancel,
          unitVec_one, one_smul]
      map_mul' := by
        intro a b
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, toAdd_mul, smul_add] }
  refine MonoidHom.mk' act ?_
  intro x y
  apply MulEquiv.ext
  intro a
  apply Multiplicative.toAdd.injective
  change unitVec k (x.val * y.val) • a.toAdd =
    unitVec k x.val • unitVec k y.val • a.toAdd
  rw [unitVec_mul, mul_smul]

abbrev Extension := Multiplicative M ⋊[unitsAction k L M] L

variable {k L M}

def graph (f : ideal k L →ₗ[k[G]] M) : L →* Extension k L M :=
  MonoidHom.mk' (fun x => ⟨Multiplicative.ofAdd (f (delta k L x)), x⟩) (by
    intro x y
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      change f (delta k L (x * y)) =
        f (delta k L x) + unitVec k x.val • f (delta k L y)
      rw [delta_mul, map_add, map_smul]
    · rfl)

theorem free_ideal_ext [IsFreeGroup L] {f g : ideal k L →ₗ[k[G]] M}
    (h : ∀ i : IsFreeGroup.Generators L,
      f (delta k L (IsFreeGroup.of i)) = g (delta k L (IsFreeGroup.of i))) :
    f = g := by
  have he : graph f = graph g := by
    apply IsFreeGroup.ext_hom
    intro i
    apply SemidirectProduct.ext
    · exact congrArg Multiplicative.ofAdd (h i)
    · rfl
  apply ideal_ext
  intro l
  exact congrArg (fun z : Extension k L M => z.left.toAdd) (DFunLike.congr_fun he l)

variable (k L)

theorem free_ideal_lift [IsFreeGroup L] (v : IsFreeGroup.Generators L → M) :
    ∃ f : ideal k L →ₗ[k[G]] M, ∀ i, f (delta k L (IsFreeGroup.of i)) = v i := by
  let u : IsFreeGroup.Generators L → Extension k L M :=
    fun i => ⟨Multiplicative.ofAdd (v i), IsFreeGroup.of i⟩
  let F : L →* Extension k L M := IsFreeGroup.lift u
  have hs : SemidirectProduct.rightHom.comp F = MonoidHom.id L := by
    apply IsFreeGroup.ext_hom
    intro i
    change (IsFreeGroup.lift u (IsFreeGroup.of i)).right = IsFreeGroup.of i
    rw [IsFreeGroup.lift_of]
  have hd (x : L) : (F x).right = x := DFunLike.congr_fun hs x
  let d : Displacement k L M :=
    { val := fun x => (F x).left.toAdd
      mul := by
        intro x y
        rw [map_mul, SemidirectProduct.mul_left, hd, toAdd_mul]
        rfl }
  refine ⟨d.lift, fun i => ?_⟩
  rw [d.lift_delta]
  change (IsFreeGroup.lift u (IsFreeGroup.of i)).left.toAdd = v i
  rw [IsFreeGroup.lift_of]
  rfl

theorem projective_ideal [IsFreeGroup L] : Module.Projective k[G] (ideal k L) := by
  apply Module.Projective.of_lifting_property''
  intro f hf
  choose v hv using fun i : IsFreeGroup.Generators L => hf (delta k L (IsFreeGroup.of i))
  obtain ⟨g, hg⟩ := free_ideal_lift k L v
  refine ⟨g, free_ideal_ext ?_⟩
  intro i
  rw [LinearMap.comp_apply, hg, hv, LinearMap.id_apply]

end Parafree.Relative
