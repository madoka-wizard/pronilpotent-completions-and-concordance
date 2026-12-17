module

import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Parafree

universe u

variable {D : Type u} [Zero D] [Add D] [Mul D]

/-- In degree n, the right product uses the terms in degrees n-j of the
series and degrees j of the finite right factor. For a skew Laurent ring,
`twist i` acts on the right coefficient by the i-th power of the automorphism. -/
def finiteRightProductCoeff (twist : Int → D → D) (a f : Int → D)
    (degrees : List Int) (n : Int) : D :=
  degrees.foldr (fun j acc => a (n - j) * twist (n - j) (f j) + acc) 0

private theorem productCoeff_zero_of_terms_zero
    (zeroMul : ∀ a : D, 0 * a = 0) (zeroAdd : (0 : D) + 0 = 0)
    {twist : Int → D → D} {a f : Int → D} {degrees : List Int} {n : Int}
    (ha : ∀ j ∈ degrees, a (n - j) = 0) :
    finiteRightProductCoeff twist a f degrees n = 0 := by
  induction degrees with
  | nil => rfl
  | cons j js ih =>
    have hj := ha j List.mem_cons_self
    have hjs := ih (fun k hk => ha k (List.mem_cons_of_mem j hk))
    change a (n - j) * twist (n - j) (f j) + finiteRightProductCoeff twist a f js n = 0
    rw [hj, zeroMul, hjs, zeroAdd]

/-- With the right denominator supported in [0,L], a series starting at L
on the positive side and ending before 0 on the negative side has zero
product with the denominator if both product expansions coincide. -/
theorem finiteCommonRightProduct_eq_zero
    (zeroMul : ∀ a : D, 0 * a = 0) (zeroAdd : (0 : D) + 0 = 0)
    {twist : Int → D → D} {aPlus aMinus f product : Int → D}
    {degrees : List Int} {L : Int}
    (hf : ∀ j ∈ degrees, 0 ≤ j ∧ j ≤ L)
    (haPlus : ∀ i < L, aPlus i = 0) (haMinus : ∀ i, 0 ≤ i → aMinus i = 0)
    (hPlus : ∀ n, product n = finiteRightProductCoeff twist aPlus f degrees n)
    (hMinus : ∀ n, product n = finiteRightProductCoeff twist aMinus f degrees n) :
    product = fun _ => 0 := by
  funext n
  by_cases hn : n < L
  · rw [hPlus]
    apply productCoeff_zero_of_terms_zero zeroMul zeroAdd
    intro j hj
    have hj' := (hf j hj).1
    exact haPlus (n - j) (by omega)
  · rw [hMinus]
    apply productCoeff_zero_of_terms_zero zeroMul zeroAdd
    intro j hj
    have hj' := (hf j hj).2
    exact haMinus (n - j) (by omega)

end Parafree
