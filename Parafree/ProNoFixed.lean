module

public import Parafree.ProStraighten
import Lean.Elab.Tactic.Omega

/-!
# No nonidentity element fixes a nonzero vector of a free module
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z b

open Relative Almost
open scoped MonoidAlgebra

variable {K : Type u} [Group K] {V : Type v} [MulAction K V]
  {I : Type w} [MulAction K I] {Z : Type z}
  {k : Type b} [CommRing k]

theorem regular_no_fixed (k : Type b) [CommRing k] (hf : NoFiniteSubgroups K) :
    NoFixedVector k K k[K] := by
  intro g hg x he
  let H : Subgroup K :=
    { carrier := {t | unitVec k t * x = x}
      one_mem' := by change unitVec k (1 : K) * x = x; rw [unitVec_one,one_mul]
      mul_mem' := fun {t u} ht hu => by
        change unitVec k (t*u) * x = x
        rw [unitVec_mul,mul_assoc,show unitVec k u * x = x from hu]
        exact ht
      inv_mem' := fun {t} ht => by
        calc
          unitVec k t⁻¹ * x = unitVec k t⁻¹ * (unitVec k t * x) := congrArg _ ht.symm
          _ = x := by rw [← mul_assoc,← unitVec_mul,inv_mul_cancel,unitVec_one,one_mul] }
  have hm : g ∈ H := he
  by_contra hn
  obtain ⟨s,hs⟩ : ∃ t, x.coeff t ≠ 0 := by
    by_contra! h
    exact hn (MonoidAlgebra.ext (Finsupp.ext h))
  have hv (t : H) : t.val * s ∈ x.coeff.support := by
    rw [Finsupp.mem_support_iff]
    have h : unitVec k t.val * x = x := t.property
    have hh := congrArg (fun y : k[K] => y.coeff (t.val*s)) h
    simp only [unitVec,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_single_mul_apply,
      inv_mul_cancel_left,one_mul] at hh
    exact hh ▸ hs
  have hfin : Finite H := Finite.of_injective
    (fun t : H => (⟨t.val*s,hv t⟩ : ↥x.coeff.support))
    (fun _ _ h => Subtype.ext (mul_right_cancel (congrArg Subtype.val h)))
  rw [hf H hfin,Subgroup.mem_bot] at hm
  exact hg hm

theorem free_no_fixed (k : Type b) [CommRing k] (hf : NoFiniteSubgroups K)
    (J : Type*) : NoFixedVector k K (J →₀ k[K]) := by
  intro g hg y hy
  ext1 j
  exact regular_no_fixed k hf g hg (y j) (congrArg (fun z : J →₀ k[K] => z j) hy)

theorem NoFixedVector.sub {Y : Type*} [AddCommGroup Y] [Module k[K] Y]
    (hy : NoFixedVector k K Y) (N : Submodule k[K] Y) : NoFixedVector k K N :=
  fun g hg y h => Subtype.ext (hy g hg y.val (congrArg Subtype.val h))

end Parafree.Pro
