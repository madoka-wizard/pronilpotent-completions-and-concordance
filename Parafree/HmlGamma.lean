module

public import Parafree.HmlFiniteTensor
import Lean.Elab.Tactic.Omega

/-!
# The canonical Gamma isomorphism for torsion-free abelian groups
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Whitehead

open Finsupp
open scoped TensorProduct

variable {A : Type} [AddCommGroup A]

def finiteSquares (a : A) : Family A := fun S => square (pick S a)

theorem trace_squares (l : A →₀ ℤ) :
    trace A (canonical A ((relations A).mkQ l)) =
      (negligible A).mkQ (linearCombination ℤ finiteSquares l) := by
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a r =>
    rw [linearCombination_single,map_smul,
      show single a r = r • symbol a from by rw [symbol,smul_single,smul_eq_mul,mul_one],
      map_smul,map_smul,map_smul]
    change r • trace A (canonical A (gamma a)) = _
    rw [canonical_gamma]
    rfl

theorem finite_relation (l : A →₀ ℤ) (h : canonical A ((relations A).mkQ l) = 0) :
    ∃ S : Finset A, l.support ⊆ S ∧ linearCombination ℤ finiteSquares l S = 0 := by
  classical
  have he := (trace_squares l).symm
  rw [h,map_zero] at he
  obtain ⟨E,hE⟩ := (show linearCombination ℤ finiteSquares l ∈ negligible A from
    (Submodule.Quotient.mk_eq_zero _).mp he)
  exact ⟨E ∪ l.support,Finset.subset_union_right,hE _ Finset.subset_union_left⟩

variable [IsAddTorsionFree A]

theorem evaluate_local (l : A →₀ ℤ) (S : Finset A) (hl : l.support ⊆ S) :
    let b := (localBasis S).2
    let q := gamma ∘ (W S).subtype
    TensorProduct.lift (extend b q) (linearCombination ℤ finiteSquares l S) =
      (relations A).mkQ l := by
  let b := (localBasis S).2
  let q := gamma ∘ (W S).subtype
  let u := TensorProduct.lift (extend b q)
  have he (a : A) (ha : a ∈ S) : u (finiteSquares a S) = gamma a := by
    refine (extension b q ((gamma_quadratic A).pre (W S).subtype) (pick S a)).trans ?_
    exact congrArg gamma (pick_mem S ha)
  change u (linearCombination ℤ finiteSquares l S) = _
  rw [linearCombination_apply,Finsupp.sum,Finset.sum_apply,map_sum]
  conv_rhs => rw [← Finsupp.sum_single l]
  rw [Finsupp.sum,map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Pi.smul_apply,map_smul,he a (hl ha),gamma,
    ← map_smul,symbol,smul_single,smul_eq_mul,mul_one]

theorem canonical_injective (A : Type) [AddCommGroup A] [IsAddTorsionFree A] :
    Function.Injective (canonical A) := by
  have hk (x : Gamma A) (hx : canonical A x = 0) : x = 0 := by
    obtain ⟨l,rfl⟩ := (relations A).mkQ_surjective x
    obtain ⟨S,hS,he⟩ := finite_relation l hx
    rw [← evaluate_local l S hS,he,map_zero]
  intro x y he
  exact sub_eq_zero.mp (hk _ (by rw [map_sub,he,sub_self]))

/-- The invariant tensor square, with no freeness assumption. -/
def iso (A : Type) [AddCommGroup A] [IsAddTorsionFree A] :
    Gamma A ≃ₗ[ℤ] fixed A :=
  LinearEquiv.ofBijective ((canonical A).codRestrict (fixed A)
    (fun x => range_fixed A ⟨x,rfl⟩)) ⟨
      fun _ _ he => canonical_injective A (congrArg Subtype.val he),
      fun x => by
        obtain ⟨z,hz⟩ := (show x.val ∈ LinearMap.range (canonical A) by
          rw [range_eq_fixed]; exact x.property)
        exact ⟨z,Subtype.ext hz⟩⟩

theorem iso_gamma (a : A) : (iso A (gamma a)).val = a ⊗ₜ[ℤ] a :=
  canonical_gamma a

theorem gamma_tf (A : Type) [AddCommGroup A] [IsAddTorsionFree A] :
    IsAddTorsionFree (Gamma A) := by
  let _ := tensor_tf A
  constructor
  intro n hn x y he
  change n • x = n • y at he
  apply canonical_injective A
  apply nsmul_right_injective hn
  change n • canonical A x = n • canonical A y
  rw [← map_nsmul,← map_nsmul,he]

end Parafree.Pro.Homology.Whitehead
