module

public import Parafree.NilpotentTargets
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

@[expose] public section

namespace Parafree

universe u

variable {G : Type u} [Group G]

theorem hasFreeKernelCover_of_free_of_epimorphism [IsFreeGroup G]
    {χ : G →* Multiplicative ℤ} (hχ : Function.Surjective χ) (p : ℕ) :
    HasFreeKernelCover G p := by
  let e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
  let _ : IsFreeGroup (⊤ : Subgroup G) := IsFreeGroup.ofMulEquiv e.symm
  exact ⟨⊤, inferInstance, ⟨0, by simp⟩, χ.comp e.toMonoidHom,
    hχ.comp e.surjective, inferInstance⟩

theorem hasFreeKernelCover_of_free [IsFreeGroup G] [Nontrivial G] (p : ℕ) :
    HasFreeKernelCover G p := by
  let e := IsFreeGroup.toFreeGroup G
  have hex : Nonempty (IsFreeGroup.Generators G) := by
    by_contra! h
    obtain ⟨a, b, hab⟩ := exists_pair_ne G
    exact hab (e.injective (Subsingleton.elim _ _))
  obtain ⟨i⟩ := hex
  let π := FreeGroup.lift (fun _ : IsFreeGroup.Generators G => Multiplicative.ofAdd (1 : ℤ))
  apply hasFreeKernelCover_of_free_of_epimorphism (χ := π.comp e.toMonoidHom) _ p
  apply Function.Surjective.comp _ e.surjective
  intro z
  refine ⟨FreeGroup.of i ^ z.toAdd, ?_⟩
  change π (FreeGroup.of i ^ z.toAdd) = z
  rw [map_zpow, show π (FreeGroup.of i) = Multiplicative.ofAdd (1 : ℤ)
    from FreeGroup.lift_apply_of]
  apply Multiplicative.toAdd.injective
  simp

end Parafree
