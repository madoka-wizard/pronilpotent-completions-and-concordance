/-
Copyright (c) 2021 Aaron Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Anderson
-/
module

public import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.Tactic.NthRewrite

/-!
# Inversion over a possibly noncommutative division ring

The geometric family and the shift identity below adapt the corresponding
arguments of Mathlib/RingTheory/HahnSeries/Summable.lean (Aaron Anderson,
Scott Carnahan, Apache 2.0) to a ring of coefficients without commutativity.
The order group is still abelian. The inverse formula is kept explicit for
later control of the homogeneous components.
-/

@[expose] public section

open Finset Function
open scoped Pointwise

noncomputable section

namespace HahnSeries.SummableFamily.Skew

open HahnModule

variable {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

section

variable [Ring R]

theorem pow_finite_co_support {x : R⟦Γ⟧} (hx : 0 < x.orderTop) (g : Γ) :
    Set.Finite {a | ((fun n ↦ x ^ n) a).coeff g ≠ 0} := by
  have hpwo : Set.IsPWO (⋃ n, support (x ^ n)) :=
    isPWO_iUnion_support_powers (zero_le_orderTop_iff.mp <| le_of_lt hx)
  by_cases h0 : x = 0; · exact h0 ▸ Set.Finite.subset (Set.finite_singleton 0) (co_support_zero g)
  by_cases hg : g ∈ ⋃ n : ℕ, { g | (x ^ n).coeff g ≠ 0 }
  swap; · exact Set.finite_empty.subset fun n hn => hg (Set.mem_iUnion.2 ⟨n, hn⟩)
  apply hpwo.isWF.induction hg
  intro y ys hy
  refine ((((antidiagonal x.isPWO_support hpwo y).finite_toSet.biUnion
    fun ij hij => hy ij.snd (mem_antidiagonal.1 (mem_coe.1 hij)).2.1 ?_).image Nat.succ).union
      (Set.finite_singleton 0)).subset ?_
  · obtain ⟨hi, _, rfl⟩ := mem_antidiagonal.1 (mem_coe.1 hij)
    exact lt_add_of_pos_left ij.2 <| lt_of_lt_of_le ((zero_lt_orderTop_iff h0).mp hx) <|
      order_le_of_coeff_ne_zero <| Function.mem_support.mp hi
  · rintro (_ | n) hn
    · exact Set.mem_union_right _ (Set.mem_singleton 0)
    · obtain ⟨i, hi, j, hj, rfl⟩ := support_mul_subset hn
      refine Set.mem_union_left _ ⟨n, Set.mem_iUnion.2 ⟨⟨j, i⟩, Set.mem_iUnion.2 ⟨?_, hi⟩⟩, rfl⟩
      simp only [mem_coe, Finset.mem_antidiagonal, mem_support, ne_eq, Set.mem_iUnion]
      exact ⟨hj, ⟨n, hi⟩, add_comm j i⟩

/-- A summable family of powers of a Hahn series `x`. If `x` has non-positive `orderTop`, then
return a junk value given by pretending `x = 0`. -/
@[simps]
def powers (x : R⟦Γ⟧) : SummableFamily Γ R ℕ where
  toFun n := (if 0 < x.orderTop then x else 0) ^ n
  isPWO_iUnion_support' := by
    by_cases h : 0 < x.orderTop
    · simp only [h, ↓reduceIte]
      exact isPWO_iUnion_support_powers (zero_le_orderTop_iff.mp <| le_of_lt h)
    · simp only [h, ↓reduceIte]
      apply isPWO_iUnion_support_powers
      rw [order_zero]
  finite_co_support' g := by
    by_cases h : 0 < x.orderTop
    · simp only [h, ↓reduceIte]
      exact pow_finite_co_support h g
    · simp only [h, ↓reduceIte]
      exact pow_finite_co_support (orderTop_zero (R := R) (Γ := Γ) ▸ WithTop.top_pos) g

theorem powers_of_orderTop_pos {x : R⟦Γ⟧} (hx : 0 < x.orderTop) (n : ℕ) :
    powers x n = x ^ n := by
  simp [hx]

variable {x : R⟦Γ⟧} (hx : 0 < x.orderTop)

include hx in
@[simp]
theorem coe_powers : ⇑(powers x) = HPow.hPow x := by
  ext1 n
  simp [hx]

include hx in
theorem embDomain_succ_smul_powers :
    (x • powers x).embDomain ⟨Nat.succ, Nat.succ_injective⟩ =
      powers x - ofFinsupp (Finsupp.single 0 1) := by
  apply SummableFamily.ext
  rintro (_ | n)
  · simp [hx]
  · -- FIXME: smul_eq_mul introduces type confusion between HahnModule and HahnSeries.
    simp [embDomain_apply, of_symm_smul_of_eq_mul, powers_of_orderTop_pos hx, pow_succ',
      -smul_eq_mul]

include hx in
theorem one_sub_self_mul_hsum_powers : (1 - x) * (powers x).hsum = 1 := by
  rw [← hsum_smul, sub_smul 1 x (powers x), one_smul, hsum_sub, ←
    hsum_embDomain (x • powers x) ⟨Nat.succ, Nat.succ_injective⟩, embDomain_succ_smul_powers hx]
  simp

end

end HahnSeries.SummableFamily.Skew

namespace Parafree.Skew

open HahnSeries

variable {Γ D : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [DivisionRing D]

theorem one_minus_single_neg_mul {x y : D⟦Γ⟧} {r : D} (hr : r * x.leadingCoeff = 1)
    (hxy : x = y + single x.order x.leadingCoeff) (oinv : Γ) (hxo : oinv + x.order = 0) :
    1 - single oinv r * x = -(single oinv r * y) := by
  nth_rw 1 [hxy]
  rw [mul_add, single_mul_single, hr, hxo,
    sub_add_eq_sub_sub_swap, sub_eq_neg_self, sub_eq_zero_of_eq single_zero_one.symm]

theorem unit_aux (x : D⟦Γ⟧) {r : D} (hr : r * x.leadingCoeff = 1)
    (oinv : Γ) (hxo : oinv + x.order = 0) :
    0 < (1 - single oinv r * x).orderTop := by
  let y := (x - single x.order x.leadingCoeff)
  by_cases hy : y = 0
  · have hrx : (single oinv) r * x = 1 := by
      rw [eq_of_sub_eq_zero hy, single_mul_single, hxo, hr, single_zero_one]
    simp only [hrx, sub_self, orderTop_zero, WithTop.top_pos]
  · have hr' : IsRegular r := (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hr)).isRegular
    have hy' : 0 < (single oinv r * y).order := by
      rw [(order_single_mul_of_isRegular hr' hy)]
      refine pos_of_lt_add_right (a := x.order) ?_
      rw [← add_assoc, add_comm x.order, hxo, zero_add]
      exact order_lt_order_of_eq_add_single (sub_add_cancel x _).symm hy
    rw [one_minus_single_neg_mul hr (sub_add_cancel x _).symm _ hxo, orderTop_neg]
    exact zero_lt_orderTop_of_order hy'


def pivot (x : D⟦Γ⟧) : D⟦Γ⟧ := single (-x.order) x.leadingCoeff⁻¹

theorem positive {x : D⟦Γ⟧} (hx : x ≠ 0) : 0 < (1 - pivot x * x).orderTop :=
  unit_aux x (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hx)) _ (neg_add_cancel _)

def geo (x : D⟦Γ⟧) : D⟦Γ⟧ := (SummableFamily.Skew.powers x).hsum

theorem mul_geo {x : D⟦Γ⟧} (hx : x ≠ 0) :
    x * (geo (1-pivot x*x) * pivot x) = 1 := by
  have he : pivot x * x * geo (1-pivot x*x) = 1 := by
    have hh := SummableFamily.Skew.one_sub_self_mul_hsum_powers (positive hx)
    rwa [sub_sub_cancel] at hh
  have hp : pivot x ≠ 0 := by intro h; simp [h] at he
  apply mul_left_cancel₀ hp
  rw [← mul_assoc,← mul_assoc,he,one_mul,mul_one]

open scoped Classical in
def skewInv (x : D⟦Γ⟧) : D⟦Γ⟧ :=
  if x = 0 then 0 else geo (1-pivot x*x) * pivot x

@[instance_reducible] def division (Γ D : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [DivisionRing D] : DivisionRing (D⟦Γ⟧) where
  inv := skewInv
  inv_zero := by change skewInv (0 : D⟦Γ⟧) = 0; simp [skewInv]
  mul_inv_cancel x hx := by change x * skewInv x = 1; rw [skewInv,if_neg hx,mul_geo hx]
  nnratCast := fun q => (q.num : D⟦Γ⟧) * skewInv (q.den : D⟦Γ⟧)
  ratCast := fun q => (q.num : D⟦Γ⟧) * skewInv (q.den : D⟦Γ⟧)
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

end Parafree.Skew
