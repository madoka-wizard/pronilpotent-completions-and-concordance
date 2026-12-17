module

public import Parafree.ProTreeModule
import Lean.Elab.Tactic.Omega

/-!
# Conjugation on linear maps and restriction of representations
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z b

open Relative
open scoped MonoidAlgebra

variable {G K J : Type u} [Group G] [Group K] [Group J]
  {k : Type b} [CommRing k] {i : K →* G} {j : J →* K}
  {X : Type v} [AddCommGroup X] [Module k X] [Module k[G] X] [IsScalarTower k k[G] X]
  {Y : Type w} [AddCommGroup Y] [Module k Y] [Module k[G] Y] [IsScalarTower k k[G] Y]
  {Z : Type z} [AddCommGroup Z] [Module k Z] [Module k[G] Z] [IsScalarTower k k[G] Z]

instance resBase (k : Type b) [CommRing k] (i : K →* G) (X : Type v)
    [AddCommGroup X] [Module k X] : Module k (Res k i X) :=
  inferInstanceAs (Module k X)

instance resTower : IsScalarTower k k[K] (Res k i X) where
  smul_assoc a r x := by
    obtain ⟨x,rfl⟩ := Res.of_onto k i x
    rw [Res.smul,Res.smul]
    change (MonoidAlgebra.mapDomain i (a • r)) • x = a • (coeffMap k i r • x)
    rw [MonoidAlgebra.mapDomain_smul,smul_assoc]
    rfl

def Res.base (k : Type b) [CommRing k] (i : K →* G)
    {X : Type v} [AddCommGroup X] [Module k X] : X ≃ₗ[k] Res k i X :=
  { Res.of k i with map_smul' := fun _ _ => rfl }

theorem scalar_swap (a : k) (t : k[G]) (x : X) : t • (a • x) = a • (t • x) := by
  rw [← IsScalarTower.algebraMap_smul k[G] a,
    ← IsScalarTower.algebraMap_smul k[G] a,coeff_comm]

def conjugate (g : G) (f : X →ₗ[k] Y) : X →ₗ[k] Y where
  toFun x := unitVec k g • f (unitVec k g⁻¹ • x)
  map_add' a b := by rw [smul_add,map_add,smul_add]
  map_smul' a b := by rw [scalar_swap,map_smul,scalar_swap];rfl

theorem conjugate_apply (g : G) (f : X →ₗ[k] Y) (x : X) :
    conjugate g f x = unitVec k g • f (unitVec k g⁻¹ • x) := rfl

@[simp] theorem conjugate_vec (g : G) (f : X →ₗ[k] Y) (x : X) :
    conjugate g f (unitVec k g • x) = unitVec k g • f x := by
  rw [conjugate_apply,← mul_smul,← unitVec_mul,inv_mul_cancel,unitVec_one,one_smul]

@[simp] theorem conjugate_one (f : X →ₗ[k] Y) : conjugate (1 : G) f = f := by
  ext x
  rw [conjugate_apply,inv_one,unitVec_one,one_smul,one_smul]

theorem conjugate_mul (g h : G) (f : X →ₗ[k] Y) :
    conjugate (g*h) f = conjugate g (conjugate h f) := by
  ext x
  simp only [conjugate_apply,unitVec_mul,mul_inv_rev,mul_smul]

def cadd (g : G) : (X →ₗ[k] Y) →+ (X →ₗ[k] Y) where
  toFun := conjugate g
  map_zero' := by ext; simp [conjugate_apply]
  map_add' f h := by ext; simp [conjugate_apply,smul_add]

@[simp] theorem cadd_apply (g : G) (f : X →ₗ[k] Y) : cadd g f = conjugate g f := rfl

@[simp] theorem conjugate_zero (g : G) :
    conjugate g (0 : X →ₗ[k] Y) = 0 := (cadd g).map_zero

theorem conjugate_add (g : G) (f h : X →ₗ[k] Y) :
    conjugate g (f+h) = conjugate g f + conjugate g h := map_add (cadd g) f h

theorem conjugate_sub (g : G) (f h : X →ₗ[k] Y) :
    conjugate g (f-h) = conjugate g f - conjugate g h := map_sub (cadd g) f h

theorem conjugate_comp (g : G) (f : Y →ₗ[k] Z) (h : X →ₗ[k] Y) :
    conjugate g (f.comp h) = (conjugate g f).comp (conjugate g h) := by
  ext x
  rw [LinearMap.comp_apply,conjugate_apply g h,conjugate_vec,conjugate_apply]
  rfl

theorem conjugate_eq (g : G) (f : X →ₗ[k] Y) :
    conjugate g f = f ↔ ∀ x, f (unitVec k g • x) = unitVec k g • f x := by
  constructor
  · intro h x
    exact (DFunLike.congr_fun h _).symm.trans (conjugate_vec _ _ _)
  intro h
  ext x
  rw [conjugate_apply,← h,← mul_smul,← unitVec_mul,mul_inv_cancel,unitVec_one,one_smul]

end Parafree.Pro
