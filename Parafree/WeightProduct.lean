module

public import Parafree.LaurentWindow
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Lean.Elab.Tactic.Omega

/-!
# Finite convolution and the sum over a list of monomials
-/

@[expose] public section

noncomputable section

namespace Parafree.Fractions

universe u

variable {D : Type u} [DivisionRing D]

theorem right_product_sum (τ : ℤ → D → D) (a : ℤ → D) (f : ℤ →₀ D) (n : ℤ) :
    rightProductCoeff τ a f n = f.sum fun j b => a (n-j) * τ (n-j) b := by
  let z := fun j => a (n-j) * τ (n-j) (f j)
  have he (l : List ℤ) : finiteRightProductCoeff τ a f l n = (l.map z).sum := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.map_cons,List.sum_cons,← ih]
      rfl
  rw [rightProductCoeff,he,← List.sum_toFinset z f.support.nodup_toList,Finset.toList_toFinset]
  rfl

theorem right_product_atoms {I : Type*} (τ : ℤ → D → D)
    (h₀ : ∀ i, τ i 0 = 0) (h₁ : ∀ i b c, τ i (b+c) = τ i b + τ i c)
    (a : ℤ → D) (S : Finset I) (j : I → ℤ) (b : I → D) (n : ℤ) :
    rightProductCoeff τ a (∑ i ∈ S, Finsupp.single (j i) (b i)) n =
      ∑ i ∈ S, a (n-j i) * τ (n-j i) (b i) := by
  classical
  rw [right_product_sum]
  have hz (t : ℤ) : a (n-t) * τ (n-t) 0 = 0 := by rw [h₀,mul_zero]
  have ha (t : ℤ) (u v : D) : a (n-t) * τ (n-t) (u+v) =
      a (n-t) * τ (n-t) u + a (n-t) * τ (n-t) v := by rw [h₁,mul_add]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h,Finsupp.sum_add_index' hz ha,
      Finsupp.sum_single_index (hz _),ih]

theorem atoms_support {I : Type*} (S : Finset I) (j : I → ℤ)
    (b : I → D) {n : ℤ} (h : n ∈ (∑ i ∈ S, Finsupp.single (j i) (b i)).support) :
    ∃ i ∈ S, j i = n := by
  by_contra! hn
  apply Finsupp.mem_support_iff.mp h
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => by rw [Finsupp.single_apply,if_neg (hn i hi)]

end Parafree.Fractions
