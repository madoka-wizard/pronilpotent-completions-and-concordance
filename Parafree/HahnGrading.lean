module

public import Parafree.HahnGeometric
public import Mathlib.Algebra.Group.Subgroup.Finite
import Lean.Elab.Tactic.Omega

/-!
# Closure of Hahn expansions with coefficients in assigned additive subgroups
-/

@[expose] public section

namespace Parafree.Skew

universe u v w z

open HahnSeries

variable {Γ : Type w} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {D : Type v} [DivisionRing D]


structure Grade (Γ : Type w) [AddCommGroup Γ] (D : Type v) [DivisionRing D] where
  part : Γ → AddSubgroup D
  one : (1 : D) ∈ part 0
  mul : ∀ {i j : Γ} {a b : D}, a ∈ part i → b ∈ part j → a*b ∈ part (i+j)

namespace Grade

variable (A : Grade Γ D) {x y : D⟦Γ⟧}

def Good (x : D⟦Γ⟧) : Prop := ∀ n, x.coeff n ∈ A.part n

omit [IsOrderedAddMonoid Γ] in
theorem single {n : Γ} {d : D} (hd : d ∈ A.part n) :
    A.Good (HahnSeries.single n d) := by
  intro m
  rcases eq_or_ne m n with rfl | h
  · simpa using hd
  simp [h]

omit [IsOrderedAddMonoid Γ] in
theorem zero : A.Good 0 := by intro n; simp

omit [IsOrderedAddMonoid Γ] in
theorem one_good : A.Good 1 := by simpa using A.single A.one

variable {A}

omit [IsOrderedAddMonoid Γ] in
theorem Good.add (hx : A.Good x) (hy : A.Good y) : A.Good (x+y) :=
  fun i => (A.part i).add_mem (hx i) (hy i)

omit [IsOrderedAddMonoid Γ] in
theorem Good.neg (hx : A.Good x) : A.Good (-x) := fun i => (A.part i).neg_mem (hx i)

omit [IsOrderedAddMonoid Γ] in
theorem Good.sub (hx : A.Good x) (hy : A.Good y) : A.Good (x-y) :=
  fun i => (A.part i).sub_mem (hx i) (hy i)

theorem Good.mul (hx : A.Good x) (hy : A.Good y) : A.Good (x*y) := by
  intro n
  rw [coeff_mul]
  refine AddSubgroup.sum_mem _ ?_
  intro ij hij
  have he : ij.1 + ij.2 = n := (Finset.mem_antidiagonal.mp hij).2.2
  exact he ▸ A.mul (hx ij.1) (hy ij.2)

theorem Good.pow (hx : A.Good x) (n : ℕ) : A.Good (x^n) := by
  induction n with
  | zero => rw [pow_zero];exact A.one_good
  | succ n ih => rw [pow_succ];exact ih.mul hx

omit [IsOrderedAddMonoid Γ] in
theorem Good.hsum {I : Type u} {s : SummableFamily Γ D I} (h : ∀ i, A.Good (s i)) :
    A.Good s.hsum := by
  intro n
  rw [SummableFamily.coeff_hsum_eq_sum]
  exact AddSubgroup.sum_mem _ (fun i _ => h i n)

theorem Good.geo (hx : A.Good x) (ho : 0 < x.orderTop) : A.Good (geo x) := by
  apply Good.hsum
  intro i
  rw [SummableFamily.Skew.powers_of_orderTop_pos ho]
  exact hx.pow i

theorem Good.inverse (hx : A.Good x) (hn : x ≠ 0)
    (hu : x.leadingCoeff⁻¹ ∈ A.part (-x.order)) : A.Good (skewInv x) := by
  have hp : A.Good (pivot x) := A.single hu
  rw [skewInv,if_neg hn]
  exact ((A.one_good.sub (hp.mul hx)).geo (positive hn)).mul hp

end Grade

end Parafree.Skew
