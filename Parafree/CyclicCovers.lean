module

public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Parafree

section CyclicOrbits

variable {ι : Type*}

/-- In coordinates (orbit, degree), the chosen successor in each infinite orbit. -/
noncomputable def orbitShift : (ι × ℤ →₀ ℤ) ≃ₗ[ℤ] (ι × ℤ →₀ ℤ) :=
  Finsupp.domLCongr ((Equiv.refl ι).prodCongr (Equiv.addRight (1 : ℤ)))

/-- The first arrow in the cyclic-cover sequence in orbit coordinates. -/
noncomputable def orbitDifference : (ι × ℤ →₀ ℤ) →ₗ[ℤ] (ι × ℤ →₀ ℤ) :=
  orbitShift.toLinearMap - LinearMap.id

/-- The second arrow adds all coefficients in each orbit. -/
noncomputable def orbitSum : (ι × ℤ →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ) :=
  Finsupp.lsum ℤ fun ij => Finsupp.lsingle ij.1

private noncomputable def orbitOrigin : (ι →₀ ℤ) →ₗ[ℤ] (ι × ℤ →₀ ℤ) :=
  Finsupp.lsum ℤ fun i => Finsupp.lsingle (i, 0)

@[simp] theorem orbitSum_single (i : ι) (n a : ℤ) :
    orbitSum (Finsupp.single (i, n) a) = Finsupp.single i a := by
  simp [orbitSum, Finsupp.lsum_single]

@[simp] private theorem orbitOrigin_single (i : ι) (a : ℤ) :
    orbitOrigin (Finsupp.single i a) = Finsupp.single (i, 0) a := by
  simp [orbitOrigin, Finsupp.lsum_single]

@[simp] theorem orbitDifference_single (i : ι) (n a : ℤ) :
    orbitDifference (Finsupp.single (i, n) a) =
      Finsupp.single (i, n + 1) a - Finsupp.single (i, n) a := by
  simp [orbitDifference, orbitShift, Finsupp.domLCongr_apply, Finsupp.domCongr_apply]

theorem orbitDifference_injective : Function.Injective (orbitDifference (ι := ι)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hstep (i : ι) (n : ℤ) : x (i, n + 1) = x (i, n) := by
    have h := congrArg (fun y : ι × ℤ →₀ ℤ => y (i, n + 1)) hx
    have : x (i, n) - x (i, n + 1) = 0 := by
      simpa [orbitDifference, orbitShift, Finsupp.domLCongr_apply,
        Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply] using h
    exact (sub_eq_zero.mp this).symm
  have hconst (i : ι) (n : ℤ) : x (i, n) = x (i, 0) := by
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (hstep i n).trans ih
    | pred n ih =>
      have h := (hstep i (-(n : ℤ) - 1)).symm
      rw [sub_add_cancel] at h
      exact h.trans ih
  ext ij
  change x (ij.1, ij.2) = 0
  rw [hconst]
  by_contra hn
  have hinj : Function.Injective (fun n : ℤ => (ij.1, n)) :=
    fun _ _ h => congrArg Prod.snd h
  have hsubset : Set.range (fun n : ℤ => (ij.1, n)) ⊆ ↑x.support := by
    rintro _ ⟨n, rfl⟩
    exact Finsupp.mem_support_iff.mpr (by rwa [hconst])
  exact (Set.infinite_range_of_injective hinj).not_finite (x.support.finite_toSet.subset hsubset)

theorem orbitSum_surjective : Function.Surjective (orbitSum (ι := ι)) := by
  intro x
  refine ⟨orbitOrigin x, ?_⟩
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i a => simp

theorem orbitSum_orbitDifference (x : ι × ℤ →₀ ℤ) :
    orbitSum (orbitDifference x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single ij a =>
    rcases ij with ⟨i, n⟩
    simp

private theorem single_sub_origin_mem_range (i : ι) (n a : ℤ) :
    Finsupp.single (i, n) a - Finsupp.single (i, (0 : ℤ)) a ∈
      LinearMap.range (orbitDifference (ι := ι)) := by
  let R := LinearMap.range (orbitDifference (ι := ι))
  have step (j : ℤ) :
      Finsupp.single (i, j + 1) a - Finsupp.single (i, j) a ∈ R :=
    ⟨Finsupp.single (i, j) a, orbitDifference_single i j a⟩
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h := R.add_mem (step n) ih
    rwa [sub_add_sub_cancel] at h
  | pred n ih =>
    have h := R.sub_mem ih (step (-(n : ℤ) - 1))
    rw [sub_add_cancel, sub_sub_sub_cancel_left] at h
    exact h

private theorem sub_origin_orbitSum_mem_range (x : ι × ℤ →₀ ℤ) :
    x - orbitOrigin (orbitSum x) ∈ LinearMap.range (orbitDifference (ι := ι)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | single ij a =>
    rcases ij with ⟨i, n⟩
    simpa using single_sub_origin_mem_range i n a

/-- The cyclic-cover sequence is exact on the underlying abelian groups in
orbit coordinates, including when there are infinitely many orbits. -/
theorem orbitDifference_range_eq_orbitSum_ker :
    LinearMap.range (orbitDifference (ι := ι)) = LinearMap.ker orbitSum := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact orbitSum_orbitDifference y
  · intro hx
    have hx' : orbitSum x = 0 := LinearMap.mem_ker.mp hx
    simpa [hx'] using sub_origin_orbitSum_mem_range x

end CyclicOrbits

/-- Once the torsion summand's cokernel vanishes, its endomorphism is injective.
The free summand needs only the injectivity given by multiplication by a
nonzero Laurent polynomial. -/
theorem injective_prod_of_surjective_finiteDimensional
    {F T : Type*} [AddCommGroup F] [Module ℚ F]
    [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]
    {f : F →ₗ[ℚ] F} {g : T →ₗ[ℚ] T}
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    Function.Injective (fun x : F × T => (f x.1, g x.2)) := by
  have hg' := LinearMap.injective_iff_surjective.mpr hg
  intro x y heq
  exact Prod.ext (hf (congrArg Prod.fst heq)) (hg' (congrArg Prod.snd heq))

end Parafree
