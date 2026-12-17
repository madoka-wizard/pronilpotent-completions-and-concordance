module

public import Parafree.HmlShapiro
import Lean.Elab.Tactic.Omega

/-!
# Conjugation corresponds to right multiplication by the inverse
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cosets

open CategoryTheory groupHomology Finsupp Cover Surface
open scoped MonoidAlgebra

variable {G Q : Type} [Group G] [Group Q] (R : Type) [CommRing R]

def right (q : Q) : Cover.regular R Q ⟶ Cover.regular R Q :=
  send _ (MonoidAlgebra.single q⁻¹ (1 : R))

theorem right_single (q b : Q) (r : R) :
    (right R q).hom (MonoidAlgebra.single b r) = MonoidAlgebra.single (b*q⁻¹) r := by
  rw [← mul_one r,← MonoidAlgebra.smul_single',map_smul,right,send,
    Rep.leftRegularHomEquiv_symm_single,act_atom,MonoidAlgebra.smul_single',mul_one]

def conj (U : Subgroup G) [U.Normal] (g : G) : U →* U :=
  (((MulAut.conj g).toMonoidHom).comp U.subtype).codRestrict U
    fun u => Subgroup.Normal.conj_mem inferInstance u.val u.property g

variable (U : Subgroup G) [U.Normal]

abbrev conjugation (g : G) : second R U ⟶ second R U :=
  groupHomology.map (B := Surface.trivial R U) (conj U g) (𝟙 (Surface.trivial R U)) 2

abbrev translation (q : G ⧸ U) :=
  (Cover.functor (projQ U) R 2).map (right R q)

abbrev shiftCoeff (q : G ⧸ U) := Rep.resMap (projQ U) (right R q)

abbrev shiftChain (q : G ⧸ U) :=
  chainsMap₂ (B := space R (projQ U)) (MonoidHom.id G) (shiftCoeff R U q)

abbrev conjChain (g : G) :=
  chainsMap₂ (B := Surface.trivial R U) (conj U g) (𝟙 (Surface.trivial R U))

theorem shift_atom (g h : G) (q b : G ⧸ U) (r : R) :
    shiftChain R U q (atom (g,h) b r) = atom (g,h) (b*q⁻¹) r := by
  rw [atom,shiftChain,map_chain₂]
  change single (g,h) ((right R q).hom (MonoidAlgebra.single b r)) = _
  rw [right_single]

theorem conj_single (g : G) (u v : U) (r : R) :
    conjChain R U g (single (u,v) r) = single (conj U g u,conj U g v) r :=
  map_chain₂ _ _ _ _ _

theorem conjugate_chain (g : G) (x : U × U →₀ R) :
    move (projQ U) (fun _ => g⁻¹) R
      (shiftChain R U (projQ U g) (incChain U R x)) = incChain U R (conjChain R U g x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a r =>
    obtain ⟨u,v⟩ := a
    rw [inc_single,shift_atom,one_mul,move_atom,conj_single,inc_single]
    have he : dest (projQ U) g⁻¹ (projQ U g)⁻¹ = 1 := by
      rw [dest,map_inv,inv_inv,mul_inv_cancel]
    simp only [walk,inv_inv,he]
    rfl

theorem equivariance (g : G) (a : second R U) :
    shapiro U R (conjugation R U g a) = translation R U (projQ U g) (shapiro U R a) := by
  induction a using H2_induction_on with
  | h x =>
    let q := projQ U g
    let y := mapCycles₂ (B := space R (projQ U)) (MonoidHom.id G)
      (shiftCoeff R U q) (incCycle U R x)
    change inc U R (groupHomology.map (B := Surface.trivial R U) (conj U g)
      (𝟙 (Surface.trivial R U)) 2 (H2π _ x)) =
        groupHomology.map (B := space R (projQ U)) (MonoidHom.id G)
          (shiftCoeff R U q) 2 (inc U R (H2π _ x))
    rw [map_pi₂ (N := Surface.trivial R U) (conj U g) (𝟙 (Surface.trivial R U)) x,
      inc_pi,inc_pi,map_pi₂ (N := space R (projQ U)) (MonoidHom.id G) (shiftCoeff R U q),
      H2π_eq_iff]
    change incChain U R (conjChain R U g x.val) - y.val ∈ _
    rw [← conjugate_chain]
    exact prism_cycle _ _ y

end Parafree.Pro.Homology.Cosets
