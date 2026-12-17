module

public import Parafree.HmlInvariant
import Lean.Elab.Tactic.Omega

/-!
# A basis over the group ring for the conjugation action
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cosets

open Finsupp Cover Family Surface
open scoped MonoidAlgebra

variable (R Q : Type) [CommRing R] [Group Q]

def flipIndex : (Bits →₀ R[Q]) →ₗ[R] (Bits →₀ R[Q]) :=
  derive fun i q => atom i q⁻¹ (1 : R)

theorem flip_atom (i : Bits) (q : Q) (r : R) :
    flipIndex R Q (atom i q r) = atom i q⁻¹ r := by
  rw [flipIndex,derive_atom,smul_atom]

theorem flip_twice (x : Bits →₀ R[Q]) : flipIndex R Q (flipIndex R Q x) = x := by
  induction x using Cosets.induction with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | point i q r => rw [flip_atom,flip_atom,inv_inv]

theorem flip_action (q : Q) (r : R) (x : Bits →₀ R[Q]) :
    flipIndex R Q (MonoidAlgebra.single q r • x) =
      r • push (right R q) (flipIndex R Q x) := by
  induction x using Cosets.induction with
  | zero => simp
  | add x y hx hy => simp only [smul_add,map_add,hx,hy]
  | point i b a =>
    have he : MonoidAlgebra.single q r • atom i b a = atom i (q*b) (r*a) := by
      rw [atom,smul_single,smul_eq_mul,MonoidAlgebra.single_mul_single]
    rw [he,flip_atom,flip_atom,mul_inv_rev,atom,atom,push_single,right_single,
      smul_single,MonoidAlgebra.smul_single']

variable {R} {G : Type} [Group G] {U : Subgroup G} [U.Normal] [Finite (G ⧸ U)] (c : Model R U)

def param : (Bits →₀ R[G ⧸ U]) →+ (action R U).asModule :=
  (action R U).asModuleEquiv.symm.toLinearMap.toAddMonoidHom.comp
    (c.up.toLinearMap.comp (flipIndex R _)).toAddMonoidHom

theorem param_linear (a : R[G ⧸ U]) (x : Bits →₀ R[G ⧸ U]) :
    param c (a • x) = a • param c x := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [add_smul,map_add,ha,hb]
  | single q r =>
    rw [Representation.single_smul]
    change c.up (flipIndex R _ (MonoidAlgebra.single q r • x)) =
      r • action R U q (c.up (flipIndex R _ x))
    rw [flip_action,map_smul,c.act]

def parametrization : (Bits →₀ R[G ⧸ U]) ≃ₗ[R[G ⧸ U]] (action R U).asModule :=
  LinearEquiv.ofBijective
    (show (Bits →₀ R[G ⧸ U]) →ₗ[R[G ⧸ U]] (action R U).asModule from
      { param c with map_smul' := param_linear c })
    ((action R U).asModuleEquiv.symm.bijective.comp
      (c.up.bijective.comp (Function.Involutive.bijective (flip_twice R _))))

def basis : Module.Basis Bits R[G ⧸ U] (action R U).asModule :=
  Module.Basis.ofRepr (parametrization c).symm

end Parafree.Pro.Homology.Cosets
