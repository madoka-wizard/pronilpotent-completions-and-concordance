module

public import Parafree.HmlQuadratic
import Lean.Elab.Tactic.Omega

/-!
# Triangular extension of a quadratic function on a free abelian group
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Whitehead

open scoped TensorProduct

variable {A B I : Type} [AddCommGroup A] [AddCommGroup B]

theorem cross_bilin (u : A →ₗ[ℤ] A →ₗ[ℤ] B) (a b : A) :
    cross (fun x => u x x) a b = u a b + u b a := by
  simp only [cross,map_add,LinearMap.add_apply]
  abel

theorem quadratic_bilin (u : A →ₗ[ℤ] A →ₗ[ℤ] B) : Quadratic fun x => u x x where
  neg a := by simp only [map_neg,LinearMap.neg_apply,neg_neg]
  add a b c := by
    rw [cross_bilin,cross_bilin,cross_bilin,map_add,LinearMap.add_apply,map_add]
    abel

theorem on_basis (b : Module.Basis I ℤ A) {q t : A → B} (h : Quadratic q) (k : Quadratic t)
    (he : ∀ i, q (b i) = t (b i)) (hp : ∀ i j, cross q (b i) (b j) = cross t (b i) (b j)) :
    q = t := by
  have hc : h.polar = k.polar := b.ext fun i => b.ext fun j => hp i j
  have hp' (x y : A) : cross q x y = cross t x y :=
    DFunLike.congr_fun (DFunLike.congr_fun hc x) y
  let f : A →ₗ[ℤ] B := Coeff.overZ (AddMonoidHom.mk' (fun x => q x - t x) <| by
    intro x y
    have hu := hp' x y
    rw [cross,cross] at hu
    apply sub_eq_zero.mp
    calc
      _ = (q (x+y) - q x - q y) - (t (x+y) - t x - t y) := by abel
      _ = 0 := sub_eq_zero.mpr hu)
  have hz : f = 0 := b.ext fun i => sub_eq_zero.mpr (he i)
  exact funext fun a => sub_eq_zero.mp (DFunLike.congr_fun hz a)

variable [LinearOrder I] (b : Module.Basis I ℤ A) (q : A → B)

def tri (i j : I) := if i < j then cross q (b i) (b j) else if i = j then q (b i) else 0

def extend : A →ₗ[ℤ] A →ₗ[ℤ] B :=
  b.constr ℤ fun i => b.constr ℤ (tri b q i)

theorem extend_basis (i j : I) : extend b q (b i) (b j) = tri b q i j := by
  rw [extend,b.constr_basis,b.constr_basis]

theorem extension (hq : Quadratic q) (a : A) :
    TensorProduct.lift (extend b q) (a ⊗ₜ[ℤ] a) = q a := by
  have he : (fun x => extend b q x x) = q := by
    apply on_basis b (quadratic_bilin _) hq
    · intro i
      rw [extend_basis]
      simp only [tri,lt_self_iff_false,if_false,if_true]
    intro i j
    rw [cross_bilin,extend_basis,extend_basis]
    rcases lt_trichotomy i j with hij|hij|hij
    · simp [tri,hij,hij.ne',hij.not_gt]
    · subst j
      simp [tri,hq.diag]
    · rw [symm q (b i) (b j)]
      simp [tri,hij,hij.ne',hij.not_gt]
  exact congrFun he a

end Parafree.Pro.Homology.Whitehead
