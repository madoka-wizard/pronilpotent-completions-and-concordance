module

public import Mathlib.Data.Int.GCD
public import Mathlib.LinearAlgebra.Finsupp.LSum

open scoped BigOperators

@[expose] public section

namespace Parafree

variable {A B : Type*}

/-- Sum of the coefficients of a permutation module. -/
noncomputable def augmentation : (A →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun _ => LinearMap.id

@[simp] theorem augmentation_single (i : A) (a : ℤ) :
    augmentation (Finsupp.single i a) = a := by
  simp [augmentation, Finsupp.lsum_single]

/-- The invariant sum of all basis vectors of a finite permutation module. -/
noncomputable def cosetSum [Fintype A] : A →₀ ℤ :=
  ∑ i : A, Finsupp.single i 1

@[simp] theorem cosetSum_apply [Fintype A] (i : A) : cosetSum i = 1 := by
  classical
  simp [cosetSum, Finsupp.single_apply, Finsupp.finsetSum_apply]

theorem cosetSum_invariant [Fintype A] (e : A ≃ A) :
    (Finsupp.domLCongr e : (A →₀ ℤ) ≃ₗ[ℤ] (A →₀ ℤ)) cosetSum = cosetSum := by
  ext i
  simp [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

theorem augmentation_cosetSum [Fintype A] :
    augmentation (cosetSum : A →₀ ℤ) = (Fintype.card A : ℤ) := by
  simp [cosetSum]

/-- For two finite permutation modules of coprime degrees, the sum of their
augmentations has a section whose image is fixed by all permutations of the
two sets. In particular it is equivariant for any pair of actions of one group. -/
theorem coprime_augmentations_split [Fintype A] [Fintype B]
    (hab : Nat.Coprime (Fintype.card A) (Fintype.card B)) :
    ∃ s : ℤ →ₗ[ℤ] ((A →₀ ℤ) × (B →₀ ℤ)),
      (∀ n, augmentation (s n).1 + augmentation (s n).2 = n) ∧
      ∀ (eA : A ≃ A) (eB : B ≃ B) (n : ℤ),
        ((Finsupp.domLCongr eA : (A →₀ ℤ) ≃ₗ[ℤ] (A →₀ ℤ)) (s n).1,
          (Finsupp.domLCongr eB : (B →₀ ℤ) ≃ₗ[ℤ] (B →₀ ℤ)) (s n).2) = s n := by
  let a := Nat.gcdA (Fintype.card A) (Fintype.card B)
  let b := Nat.gcdB (Fintype.card A) (Fintype.card B)
  let s : ℤ →ₗ[ℤ] ((A →₀ ℤ) × (B →₀ ℤ)) :=
    (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (a • cosetSum, b • cosetSum)
  refine ⟨s, ?_, ?_⟩
  · intro n
    change augmentation (n • (a • (cosetSum : A →₀ ℤ))) +
      augmentation (n • (b • (cosetSum : B →₀ ℤ))) = n
    have hbez : a * (Fintype.card A : ℤ) + b * (Fintype.card B : ℤ) = 1 := by
      rw [mul_comm a, mul_comm b, ← Nat.gcd_eq_gcd_ab, hab.gcd_eq_one]
      rfl
    simp only [map_smul, augmentation_cosetSum, smul_eq_mul, ← mul_add, hbez, mul_one]
  · intro eA eB n
    change ((Finsupp.domLCongr eA : (A →₀ ℤ) ≃ₗ[ℤ] (A →₀ ℤ))
        (n • (a • cosetSum)),
      (Finsupp.domLCongr eB : (B →₀ ℤ) ≃ₗ[ℤ] (B →₀ ℤ))
        (n • (b • cosetSum))) = (n • (a • cosetSum), n • (b • cosetSum))
    simp only [map_smul, cosetSum_invariant]

end Parafree
