module

public import Parafree.ProConjugate
import Lean.Elab.Tactic.Omega

/-!
# Invariant maps and linear maps over a subgroup ring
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

def invariant (i : K →* G) (f : X →ₗ[k] Y) := ∀ g, conjugate (i g) f = f

theorem invariant_iff (i : K →* G) (f : X →ₗ[k] Y) :
    invariant i f ↔ ∀ (g : K) x, f (unitVec k (i g) • x) = unitVec k (i g) • f x :=
  forall_congr' (fun g => conjugate_eq _ _)

def linF (f : X →ₗ[k] Y) (h : ∀ g : G, conjugate g f = f) : X →ₗ[k[G]] Y where
  toFun := f
  map_add' := map_add f
  map_smul' := check_units f.toAddMonoidHom (fun g => (conjugate_eq g f).mp (h g)) (by
    intro r x
    change f _ = _ • f x
    rw [IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul,map_smul])

theorem invariant_all (f : X →ₗ[k[G]] Y) (g : G) :
    conjugate g (f.restrictScalars k) = f.restrictScalars k :=
  (conjugate_eq _ _).mpr (fun x => map_smul f (unitVec k g) x)

def resLin (i : K →* G) (f : X →ₗ[k] Y) : Res k i X →ₗ[k] Res k i Y :=
  (Res.base k i).toLinearMap.comp (f.comp (Res.base k i).symm.toLinearMap)

theorem resLin_conjugate (i : K →* G) (f : X →ₗ[k] Y) (g : K) :
    conjugate g (resLin i f) = resLin i (conjugate (i g) f) := by
  ext x
  obtain ⟨x,rfl⟩ := Res.of_onto k i x
  change unitVec k g • resLin i f (unitVec k g⁻¹ • Res.of k i x) =
    Res.of k i (unitVec k (i g) • f (unitVec k (i g)⁻¹ • x))
  rw [Res.vec,map_inv]
  exact Res.vec (k := k) (i := i) (X := Y) g (f (unitVec k (i g)⁻¹ • x))

def invariant.restrict {f : X →ₗ[k] Y} (h : invariant i f) :
    Res k i X →ₗ[k[K]] Res k i Y :=
  linF (resLin i f) (by intro a;rw [resLin_conjugate,h a])

end Parafree.Pro
