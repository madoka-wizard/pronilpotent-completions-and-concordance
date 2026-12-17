module

import Lean.Elab.Tactic.Omega

public section

namespace Parafree

/-- The linear growth term in the rank calculation is determined by the cover
ranks, since the error is bounded uniformly in the degree of the cover. -/
theorem rank_eq_of_bounded_error {p b e C : Nat} (hp : 1 < p) {error : Nat → Nat}
    (h : ∀ n : Nat, p ^ n * b = p ^ n * e + error n)
    (hbound : ∀ n, error n ≤ C) :
    b = e ∧ error 0 = 0 := by
  have hlarge : C < p ^ (C + 1) := by
    have hle (n : Nat) : n + 1 ≤ p ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.pow_succ]
        calc
          n + 1 + 1 ≤ (n + 1) * 2 := by omega
          _ ≤ p ^ n * p := Nat.mul_le_mul ih hp
    exact Nat.lt_of_lt_of_le (by omega) (hle (C + 1))
  have hle : e ≤ b := by
    have h0 := h 0
    simp only [Nat.pow_zero, Nat.one_mul] at h0
    omega
  have heq : b = e := by
    by_cases hne : b = e
    · exact hne
    · have hlt : e + 1 ≤ b := by omega
      have hmul := Nat.mul_le_mul_left (p ^ (C + 1)) hlt
      rw [Nat.mul_add, Nat.mul_one, h] at hmul
      have hC := hbound (C + 1)
      omega
  have h0 := h 0
  simp only [Nat.pow_zero, Nat.one_mul, heq] at h0
  exact ⟨heq, by omega⟩

end Parafree
