module

public import Parafree.LaurentSupport
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

@[expose] public section

namespace Parafree

section Coefficients

variable {D : Type*} [Ring D]

/-- Coefficients of a Laurent series multiplied on the right by a Laurent polynomial.
For a skew Laurent ring, `twist i` is the action of the i-th power of the
Laurent variable on coefficients. The sum is finite for either direction of expansion. -/
noncomputable def rightProductCoeff (twist : ℤ → D → D) (a : ℤ → D)
    (f : ℤ →₀ D) (n : ℤ) : D :=
  finiteRightProductCoeff twist a f f.support.toList n

/-- The two products have disjoint support if the retained coefficients of both
expansions vanish. An element represented by the same coefficients on both sides
is then zero in every degree. -/
theorem commonRightProduct_eq_zero {twist : ℤ → D → D}
    {aPlus aMinus product : ℤ → D} {f : ℤ →₀ D} {L : ℤ}
    (hf : ∀ j ∈ f.support, 0 ≤ j ∧ j ≤ L)
    (haPlus : ∀ i < L, aPlus i = 0) (haMinus : ∀ i, 0 ≤ i → aMinus i = 0)
    (hPlus : ∀ n, product n = rightProductCoeff twist aPlus f n)
    (hMinus : ∀ n, product n = rightProductCoeff twist aMinus f n) :
    product = 0 := by
  exact finiteCommonRightProduct_eq_zero zero_mul (zero_add 0)
    (fun j hj => hf j (Finset.mem_toList.mp hj)) haPlus haMinus hPlus hMinus

end Coefficients

section Normalization

variable {D X ι : Type*} [DivisionRing D] [AddCommGroup X] [Module D X]

/-- Data needed for the comparison over the kernel's division ring. The predicate
`polynomial` singles out elements whose two expansions are the expansion of a
single Laurent polynomial vector. -/
structure LaurentWindow (D X ι : Type*) [DivisionRing D] [AddCommGroup X] [Module D X] where
  plus : ι → ℤ → X →ₗ[D] D
  minus : ι → ℤ → X →ₗ[D] D
  twist : ℤ → D → D
  denominator : ℤ →₀ D
  upper : ℤ
  denominator_support : ∀ j ∈ denominator.support, 0 ≤ j ∧ j ≤ upper
  rightMul : X →ₗ[D] X
  rightMul_injective : Function.Injective rightMul
  polynomial : Submodule D X
  plus_product : ∀ (x : X) i n, plus i n (rightMul x) =
    rightProductCoeff twist (fun j => plus i j x) denominator n
  minus_product : ∀ (x : X) i n, minus i n (rightMul x) =
    rightProductCoeff twist (fun j => minus i j x) denominator n
  polynomial_agree : ∀ {x : X}, x ∈ polynomial → ∀ i n, plus i n x = minus i n x
  plus_detects_zero : ∀ x : X, (∀ i n, plus i n x = 0) → x = 0

theorem LaurentWindow.eq_zero_of_retained_coefficients_eq_zero
    (w : LaurentWindow D X ι) {x : X} (hx : w.rightMul x ∈ w.polynomial)
    (hPlus : ∀ i n, n < w.upper → w.plus i n x = 0)
    (hMinus : ∀ i n, 0 ≤ n → w.minus i n x = 0) : x = 0 := by
  apply w.rightMul_injective
  rw [map_zero]
  apply w.plus_detects_zero
  intro i n
  have hz : (fun j => w.plus i j (w.rightMul x)) = 0 :=
    commonRightProduct_eq_zero w.denominator_support (hPlus i) (hMinus i)
      (w.plus_product x i)
      (fun j => (w.polynomial_agree hx i j).trans (w.minus_product x i j))
  exact congrFun hz n

/-- If two elements have the same normalized retained coefficients, then their
normalized values coincide. Both values can use the same right denominator
because scalar multiplication here is on the left. -/
theorem LaurentWindow.normalized_eq
    (w : LaurentWindow D X ι) {x y : X} {a b : D}
    (hx : w.rightMul x ∈ w.polynomial) (hy : w.rightMul y ∈ w.polynomial)
    (hPlus : ∀ i n, n < w.upper → a⁻¹ * w.plus i n x = b⁻¹ * w.plus i n y)
    (hMinus : ∀ i n, 0 ≤ n → a⁻¹ * w.minus i n x = b⁻¹ * w.minus i n y) :
    a⁻¹ • x = b⁻¹ • y := by
  apply sub_eq_zero.mp
  apply w.eq_zero_of_retained_coefficients_eq_zero
  · rw [map_sub, map_smul, map_smul]
    exact w.polynomial.sub_mem (w.polynomial.smul_mem _ hx) (w.polynomial.smul_mem _ hy)
  · intro i n hn
    simpa [smul_eq_mul] using sub_eq_zero.mpr (hPlus i n hn)
  · intro i n hn
    simpa [smul_eq_mul] using sub_eq_zero.mpr (hMinus i n hn)

private theorem inv_mul_eq_neg_of_affine_fixed {a v c : D} (ha : a - 1 ≠ 0)
    (hv : a * v + c = v) : (a - 1)⁻¹ * c = -v := by
  have hc : c = -((a - 1) * v) := by
    rw [sub_mul, one_mul, neg_sub]
    exact eq_sub_iff_add_eq.mpr (by rwa [add_comm])
  rw [hc, mul_neg, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

/-- Two nonidentity elements fixing the same retained coefficient vectors
have equal normalized values in the ambient module. -/
theorem LaurentWindow.normalized_eq_of_affine_fixed
    (w : LaurentWindow D X ι) {x y : X} {a b : D}
    (ha : a - 1 ≠ 0) (hb : b - 1 ≠ 0)
    (hx : w.rightMul x ∈ w.polynomial) (hy : w.rightMul y ∈ w.polynomial)
    (vPlus vMinus : ι → ℤ → D)
    (hPlus : ∀ i n, n < w.upper →
      a * vPlus i n + w.plus i n x = vPlus i n ∧
      b * vPlus i n + w.plus i n y = vPlus i n)
    (hMinus : ∀ i n, 0 ≤ n →
      a * vMinus i n + w.minus i n x = vMinus i n ∧
      b * vMinus i n + w.minus i n y = vMinus i n) :
    (a - 1)⁻¹ • x = (b - 1)⁻¹ • y := by
  apply w.normalized_eq hx hy
  · intro i n hn
    obtain ⟨hg, hh⟩ := hPlus i n hn
    exact (inv_mul_eq_neg_of_affine_fixed ha hg).trans
      (inv_mul_eq_neg_of_affine_fixed hb hh).symm
  · intro i n hn
    obtain ⟨hg, hh⟩ := hMinus i n hn
    exact (inv_mul_eq_neg_of_affine_fixed ha hg).trans
      (inv_mul_eq_neg_of_affine_fixed hb hh).symm

/-- The vertex stabilizer calculation, given its group of affine fixed points
and separation of pairs by the normalized ambient derivation. -/
theorem LaurentWindow.isCyclic_of_affine_fixed {K : Type*} [Group K]
    (w : LaurentWindow D X ι) (S : Subgroup K)
    (a : K → D) (b : K → X) (vPlus vMinus : ι → ℤ → D)
    (ha : ∀ g ≠ 1, a g - 1 ≠ 0)
    (hpoly : ∀ g ∈ S, w.rightMul (b g) ∈ w.polynomial)
    (hPlus : ∀ g ∈ S, ∀ i n, n < w.upper →
      a g * vPlus i n + w.plus i n (b g) = vPlus i n)
    (hMinus : ∀ g ∈ S, ∀ i n, 0 ≤ n →
      a g * vMinus i n + w.minus i n (b g) = vMinus i n)
    (hseparate : ∀ g h : K, g ≠ 1 → h ≠ 1 →
      (a g - 1)⁻¹ • b g = (a h - 1)⁻¹ • b h → Commute g h)
    (hcyclic : ∀ g : K, g ≠ 1 → IsCyclic (Subgroup.centralizer ({g} : Set K))) :
    IsCyclic S := by
  by_cases hn : ∃ g ∈ S, g ≠ 1
  · obtain ⟨g, hg, hg1⟩ := hn
    let C := Subgroup.centralizer ({g} : Set K)
    letI : IsCyclic C := hcyclic g hg1
    have hSC : S ≤ C := by
      intro h hh
      by_cases hh1 : h = 1
      · simpa [hh1] using C.one_mem
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      exact (hseparate g h hg1 hh1 (w.normalized_eq_of_affine_fixed
        (ha g hg1) (ha h hh1) (hpoly g hg) (hpoly h hh) vPlus vMinus
        (fun i n hcut => ⟨hPlus g hg i n hcut, hPlus h hh i n hcut⟩)
        (fun i n hcut => ⟨hMinus g hg i n hcut, hMinus h hh i n hcut⟩))).symm
    exact isCyclic_of_injective (Subgroup.inclusion hSC) (Subgroup.inclusion_injective hSC)
  · have hbot : S = ⊥ := by
      apply le_antisymm _ bot_le
      intro g hg
      by_contra hne
      exact hn ⟨g, hg, fun hg1 => hne (by simp [hg1])⟩
    rw [hbot]
    infer_instance

end Normalization

end Parafree
