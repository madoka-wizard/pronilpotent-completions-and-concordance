module

public import Parafree.HmlNorm
import Lean.Elab.Tactic.Omega

/-!
# The action on subgroup homology, inclusion and transfer
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cosets

open CategoryTheory groupHomology Finsupp Cover Surface
open scoped MonoidAlgebra

variable {G : Type} [Group G] (R : Type) [CommRing R] (U : Subgroup G) [U.Normal]

/-- The descended conjugation action on the homology of a normal subgroup. -/
def action : Representation R (G ⧸ U) (second R U) where
  toFun q := (shapiro U R).symm.toLinearMap.comp
    ((translation R U q).hom.comp (shapiro U R).toLinearMap)
  map_one' := by
    apply LinearMap.ext
    intro x
    change (shapiro U R).symm (translation R U 1 (shapiro U R x)) = x
    rw [translation, right_one, CategoryTheory.Functor.map_id]
    exact (shapiro U R).symm_apply_apply x
  map_mul' q b := by
    apply LinearMap.ext
    intro x
    change (shapiro U R).symm (translation R U (q*b) (shapiro U R x)) =
      (shapiro U R).symm (translation R U q (shapiro U R
        ((shapiro U R).symm (translation R U b (shapiro U R x)))))
    erw [LinearEquiv.apply_symm_apply,translation,right_mul,CategoryTheory.Functor.map_comp,ModuleCat.comp_apply]

theorem action_apply (q : G ⧸ U) (x : second R U) :
    shapiro U R (action R U q x) = translation R U q (shapiro U R x) :=
  (shapiro U R).apply_symm_apply _

theorem action_conj (g : G) (x : second R U) :
    action R U (projQ U g) x = conjugation R U g x :=
  (shapiro U R).injective ((action_apply R U _ _).trans (equivariance R U g x).symm)

abbrev inclusion : second R U ⟶ second R G :=
  groupHomology.map (B := Surface.trivial R G) U.subtype (𝟙 (Surface.trivial R U)) 2

theorem inclusion_apply (x : second R U) :
    inclusion R U x = (Cover.functor (projQ U) R 2).map (aug R _) (shapiro U R x) := by
  let f := Rep.resMap (projQ U) (aug R (G ⧸ U))
  have he : delta U R ≫ (Rep.resFunctor U.subtype).map f = 𝟙 (Surface.trivial R U) := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro r
    change (aug R (G ⧸ U)).hom ((delta U R).hom r) = r
    rw [delta_apply,aug_single]
  have hc := groupHomology.map_comp (A := Surface.trivial R U) (B := space R (projQ U))
    (C := Surface.trivial R G) U.subtype (MonoidHom.id G) (delta U R) f 2
  erw [he] at hc
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hc) x

theorem inclusion_action (q : G ⧸ U) (x : second R U) :
    inclusion R U (action R U q x) = inclusion R U x := by
  have hc := (Cover.functor (projQ U) R 2).map_comp (right R q) (aug R (G ⧸ U))
  rw [aug_right] at hc
  rw [inclusion_apply,inclusion_apply]
  exact (congrArg (fun y => (Cover.functor (projQ U) R 2).map (aug R _) y)
    (action_apply R U q x)).trans (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hc.symm)
      (shapiro U R x))

variable [Finite (G ⧸ U)]

/-- Transfer in degree two, expressed by the norm and the explicit Shapiro inverse. -/
def transfer : second R G →ₗ[R] second R U :=
  let _ := Fintype.ofFinite (G ⧸ U)
  (shapiro U R).symm.toLinearMap.comp
    ((Cover.functor (projQ U) R 2).map (Cosets.norm R (G ⧸ U))).hom

theorem transfer_apply (x : second R G) :
    let _ := Fintype.ofFinite (G ⧸ U)
    shapiro U R (transfer R U x) = (Cover.functor (projQ U) R 2).map (Cosets.norm R _) x :=
  (shapiro U R).apply_symm_apply _

theorem transfer_cycle (s : Wreath.Transversal U) (x : cycles₂ (Surface.trivial R G)) :
    let _ := Fintype.ofFinite (G ⧸ U)
    let f := Rep.resMap (projQ U) (Cosets.norm R (G ⧸ U))
    transfer R U (H2π _ x) = H2π _ (projected s
      (mapCycles₂ (B := space R (projQ U)) (MonoidHom.id G) f x)) := by
  let _ := Fintype.ofFinite (G ⧸ U)
  let f := Rep.resMap (projQ U) (Cosets.norm R (G ⧸ U))
  change (shapiro U R).symm
    (groupHomology.map (B := space R (projQ U)) (MonoidHom.id G) f 2 (H2π _ x)) = _
  erw [map_pi₂ (N := space R (projQ U)) (MonoidHom.id G) f x,shapiro_symm s]

end Parafree.Pro.Homology.Cosets
