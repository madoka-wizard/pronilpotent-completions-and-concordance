module

public import Parafree.HmlLatticeRational
public import Parafree.HmlWedgeFormula
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Parafree.HmlTheoremC
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Detection of exterior products by the rational determinant
-/

noncomputable section

namespace Parafree.Adic.Lattice

open CategoryTheory CategoryTheory.Limits Bar
open scoped Classical TensorProduct

variable {α G : Type} {p n : ℕ}

variable {A : Type} [AddCommGroup A]

def det (f : A →+ (Fin n → ℚ)) : A [⋀^Fin n]→ₗ[ℤ] ℚ where
  toFun v := Matrix.detRowAlternating (f ∘ v)
  map_update_add' v i a b := by
    rename_i d
    have hd : d = instDecidableEqFin n := Subsingleton.elim _ _
    subst d
    simp only [Function.comp_update,map_add]
    exact Matrix.detRowAlternating.map_update_add _ _ _ _
  map_update_smul' v i z a := by
    rename_i d
    have hd : d = instDecidableEqFin n := Subsingleton.elim _ _
    subst d
    simp only [Function.comp_update,map_zsmul]
    rw [← Int.cast_smul_eq_zsmul ℚ z (f a),Matrix.detRowAlternating.map_update_smul,
      Int.cast_smul_eq_zsmul]
  map_eq_zero_of_eq' v i j he hne :=
    Matrix.detRowAlternating.map_eq_zero_of_eq _ (congrArg f he) hne

theorem det_basis {v : Fin n → A} (f : A →+ (Fin n → ℚ))
    (hf : ∀ i, f (v i) = Pi.single i 1) : det f v = 1 := by
  have he : f ∘ v = (1 : Matrix (Fin n) (Fin n) ℚ) := by
    funext i j
    rw [Function.comp_apply,hf,Pi.single_apply,Matrix.one_apply]
    simp [eq_comm]
  change Matrix.detRowAlternating (f ∘ v) = 1
  rw [he]
  exact Matrix.det_one

theorem nonzero_wedge {v : Fin n → A} (f : A →+ (Fin n → ℚ))
    (hf : ∀ i, f (v i) = Pi.single i 1) : exteriorPower.ιMulti ℤ n v ≠ 0 := by
  intro h
  have hh := congrArg (exteriorPower.alternatingMapLinearEquiv (det f)) h
  rw [map_zero,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,det_basis f hf] at hh
  exact one_ne_zero hh

theorem nonzero_symbol [hp : Fact p.Prime] (n : ℕ) :
    ∃ v : Fin n → Multiplicative (Zp p), wedge v ≠ 0 := by
  obtain ⟨v,hv⟩ := independent p n
  obtain ⟨f,hf⟩ := dual hv
  let g : Additive (Multiplicative (Zp p)) →+ (Fin n → ℚ) :=
    AddMonoidHom.mk' (fun x => f x.toMul.toAdd) (fun x y => map_add f _ _)
  exact ⟨Multiplicative.ofAdd ∘ v,nonzero_wedge g (v := Additive.ofMul ∘
    (Multiplicative.ofAdd ∘ v)) hf⟩

end Parafree.Adic.Lattice

end

/-!
## Integral and finite coefficients for the additive group of p-adic integers
-/

noncomputable section

namespace Parafree.Adic.Lattice

open CategoryTheory CategoryTheory.Limits Bar
open scoped Classical TensorProduct

variable {α G : Type} {p n : ℕ}

variable [hp : Fact p.Prime]

theorem adic_tf : NoFiniteSubgroups (Multiplicative (Zp p)) := by
  intro H hH
  apply (Subgroup.eq_bot_iff_forall H).mpr
  intro x hx
  have he : x ^ Nat.card H = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨x,hx⟩ : H)))
  apply Multiplicative.toAdd.injective
  change x.toAdd = 0
  apply mul_injective (Nat.card H) Nat.card_pos.ne'
  change Nat.card H • x.toAdd = Nat.card H • (0 : Zp p)
  rw [← toAdd_pow,he,smul_zero]
  rfl

theorem integral_nonzero (n : ℕ) : Nontrivial (Hom (Multiplicative (Zp p)) ℤ n) := by
  obtain ⟨v,hv⟩ := nonzero_symbol (p := p) n
  exact ⟨symbol _ ℤ n v 1,0,fun h => hv (by
    rw [← integral_symbol adic_tf,h,map_zero])⟩

theorem finite_zero (M : Rep.{0} ℤ (Multiplicative (Zp p))) [Finite M] (n : ℕ) (hn : 2 ≤ n) :
    IsZero (groupHomology M n) :=
  all_finite M adic_tf (adic_rank_one hp.out (MulEquiv.refl _)) n hn

theorem rank_one (n : ℕ) (hn : 2 ≤ n) :
    Nontrivial (Hom (Multiplicative (Zp p)) ℤ n) ∧
      IsZero (Hom (Multiplicative (Zp p)) (ZMod p) n) :=
  ⟨integral_nonzero n,finite_zero (Tr _ _) _ hn⟩

end Parafree.Adic.Lattice

end
