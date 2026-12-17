module

public import Parafree.Induction
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.GroupTheory.Index

/-!
# Integral linearity and finite extensions

Adding the trivial summand ℤ before induction includes the case of the
unique faithful representation of a trivial subgroup in degree zero.
-/

@[expose] public section

namespace Parafree

universe u v

/-- The integral linearity assertion of consequence E. -/
def IntegrallyLinear (G : Type u) [Group G] : Prop :=
  ∃ (N : ℕ) (f : G →* Matrix.GeneralLinearGroup (Fin N) ℤ), Function.Injective f

variable {G : Type u} [Group G] {R : Type*} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]

theorem matrix_of_faithful [StrongRankCondition R] [Module.Free R V] [Module.Finite R V]
    (ρ : G →* Module.End R V) (hρ : Function.Injective ρ) :
    ∃ (n : ℕ) (f : G →* Matrix.GeneralLinearGroup (Fin n) R), Function.Injective f := by
  let e := (LinearMap.toMatrixAlgEquiv (Module.finBasis R V)).toMulEquiv
  let f := e.toMonoidHom.comp ρ
  refine ⟨_, f.toHomUnits, ?_⟩
  intro x y he
  exact hρ (e.injective (congrArg Units.val he))

namespace Induction

noncomputable def pad (ρ : G →* Module.End R V) : G →* Module.End R (V × R) where
  toFun g := (ρ g).prodMap (LinearMap.id : Module.End R R)
  map_one' := by
    rw [map_one ρ]
    rfl
  map_mul' x y := by
    rw [map_mul ρ]
    rfl

theorem pad_injective {ρ : G →* Module.End R V} (hρ : Function.Injective ρ) :
    Function.Injective (pad ρ) := by
  intro x y he
  apply hρ
  apply LinearMap.ext
  intro v
  exact congrArg (fun f : Module.End R (V × R) => (f (v, 0)).1) he

end Induction

theorem IntegrallyLinear.of_finiteIndex {H : Subgroup G} [H.FiniteIndex]
    (h : IntegrallyLinear H) : IntegrallyLinear G := by
  obtain ⟨n, ρ, hρ⟩ := h
  let V := Fin n → ℤ
  let e := (Matrix.toLinAlgEquiv' (R := ℤ) (n := Fin n)).toMulEquiv
  let σ : H →* Module.End ℤ V := e.toMonoidHom.comp ((Units.coeHom _).comp ρ)
  have hσ : Function.Injective σ := by
    intro x y he
    exact hρ (Units.val_injective (e.injective he))
  exact matrix_of_faithful (Induction.induced (Induction.pad σ))
    (Induction.induced_injective _ (Induction.pad_injective hσ))

end Parafree
