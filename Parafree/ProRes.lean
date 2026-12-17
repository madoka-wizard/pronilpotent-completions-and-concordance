module

public import Parafree.ProDefect
import Lean.Elab.Tactic.Omega

/-!
# Restriction of scalars for a homomorphism of groups
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z b

open Relative
open scoped MonoidAlgebra

variable {G K J : Type u} [Group G] [Group K] [Group J]
  {k : Type b} [CommRing k] {i : K →* G} {j : J →* K}
  {X : Type v} [AddCommGroup X] [Module k[G] X]
  {Y : Type w} [AddCommGroup Y] [Module k[G] Y]
  {Z : Type z} [AddCommGroup Z] [Module k[G] Z]

abbrev coeffMap (k : Type b) [CommRing k] (i : K →* G) : k[K] →+* k[G] :=
  MonoidAlgebra.mapDomainRingHom k i

@[simp] theorem coeffMap_vec (k : Type b) [CommRing k] (i : K →* G) (x : K) :
    coeffMap k i (unitVec k x) = unitVec k (i x) := by
  simp [coeffMap,unitVec]

@[simp] theorem coeffMap_cast (k : Type b) [CommRing k] (i : K →* G) (r : k) :
    coeffMap k i (algebraMap k k[K] r) = algebraMap k k[G] r :=
  MonoidAlgebra.mapDomain_algebraMap k i r

theorem coeffMap_comp (k : Type b) [CommRing k] (i : K →* G) (j : J →* K) (x : k[J]) :
    coeffMap k i (coeffMap k j x) = coeffMap k (i.comp j) x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simp [coeffMap]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul a x hx => rw [Algebra.smul_def,map_mul,map_mul,map_mul,coeffMap_cast,
      coeffMap_cast,coeffMap_cast,hx]

theorem check_units (f : X →+ Y)
    (hu : ∀ (g : G) x, f (unitVec k g • x) = unitVec k g • f x)
    (hs : ∀ (r : k) x, f (algebraMap k k[G] r • x) = algebraMap k k[G] r • f x)
    (a : k[G]) (x : X) : f (a • x) = a • f x := by
  induction a using MonoidAlgebra.induction_on with
  | of g => exact hu g x
  | add a b ha hb => rw [add_smul,map_add,ha,hb,add_smul]
  | smul r a ha => rw [Algebra.smul_def,mul_smul,mul_smul,hs,ha]

def Res (k : Type b) [CommRing k] (i : K →* G) (X : Type v) := X

instance (k : Type b) [CommRing k] (i : K →* G) (X : Type v) [AddCommGroup X] :
    AddCommGroup (Res k i X) := inferInstanceAs (AddCommGroup X)

instance (i : K →* G) : Module k[K] (Res k i X) := Module.compHom X (coeffMap k i)

namespace Res

def of (k : Type b) [CommRing k] (i : K →* G) {X : Type v} [AddCommGroup X] :
    X ≃+ Res k i X := AddEquiv.refl X

theorem of_onto (k : Type b) [CommRing k] (i : K →* G) (x : Res k i X) :
    ∃ a : X, of k i a = x := ⟨x,rfl⟩

theorem smul (r : k[K]) (x : X) : r • of k i x = of k i (coeffMap k i r • x) := rfl

theorem vec (g : K) (x : X) : unitVec k g • of k i x = of k i (unitVec k (i g) • x) := by
  rw [smul,coeffMap_vec]

theorem cast (a : k) (x : X) :
    algebraMap k k[K] a • of k i x = of k i (algebraMap k k[G] a • x) := by
  rw [smul,coeffMap_cast]

def map (i : K →* G) (f : X →ₗ[k[G]] Y) : Res k i X →ₗ[k[K]] Res k i Y where
  toFun x := of k i (f ((of k i).symm x))
  map_add' x y := map_add f _ _
  map_smul' a x := map_smul f (coeffMap k i a) _

@[simp] theorem map_of (f : X →ₗ[k[G]] Y) (x : X) :
    map i f (of k i x) = of k i (f x) := rfl

theorem surj {f : X →ₗ[k[G]] Y} (i : K →* G) (hf : Function.Surjective f) :
    Function.Surjective (map i f) := fun y => hf y

theorem inj {f : X →ₗ[k[G]] Y} (i : K →* G) (hf : Function.Injective f) :
    Function.Injective (map i f) := fun _ _ he => hf he

def flatten (k : Type b) [CommRing k] (i : K →* G) (j : J →* K)
    (X : Type v) [AddCommGroup X] [Module k[G] X] :
    Res k j (Res k i X) ≃ₗ[k[J]] Res k (i.comp j) X where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := congrArg (fun r : k[G] => r • (show X from x)) (coeffMap_comp k i j a)

end Res

end Parafree.Pro
