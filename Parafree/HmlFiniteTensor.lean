module

public import Parafree.HmlTrace
import Lean.Elab.Tactic.Omega

/-!
# Finite witnesses for tensor equations and fixed points
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Whitehead

open scoped TensorProduct

variable {A : Type} [AddCommGroup A]

theorem finite_fixed (x : T A) (hx : swap A x = x) :
    ∃ (S : Finset A) (y : T (W S)), swap (W S) y = y ∧ promote S y = x := by
  classical
  obtain ⟨f,E,he,ht,hf⟩ := represents x
  rw [hx,he,equal_tails] at ht
  obtain ⟨D,hd⟩ := ht
  exact ⟨E ∪ D,f _,(hd _ Finset.subset_union_right).symm,hf _ Finset.subset_union_left⟩

theorem finite_equation (x : T A) (n : ℕ) (h : n • x = 0) :
    ∃ (S : Finset A) (y : T (W S)), n • y = 0 ∧ promote S y = x := by
  classical
  obtain ⟨f,E,he,_,hf⟩ := represents x
  have he' : (negligible A).mkQ (n • f) = 0 := by
    rw [map_nsmul,← he,← map_nsmul,h,map_zero]
  obtain ⟨D,hd⟩ := (show n • f ∈ negligible A from (Submodule.Quotient.mk_eq_zero _).mp he')
  exact ⟨E ∪ D,f _,hd _ Finset.subset_union_right,hf _ Finset.subset_union_left⟩

variable [IsAddTorsionFree A]

omit [IsAddTorsionFree A] in
theorem finite_span (S : Finset A) : Module.Finite ℤ (W S) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span S.finite_toSet)

def localBasis (S : Finset A) : Σ n : ℕ, Module.Basis (Fin n) ℤ (W S) :=
  let _ := finite_span S
  Module.basisOfFiniteTypeTorsionFree'

theorem tensor_tf (A : Type) [AddCommGroup A] [IsAddTorsionFree A] :
    IsAddTorsionFree (T A) := by
  constructor
  intro n hn x y he
  change n • x = n • y at he
  obtain ⟨S,z,hz,hxy⟩ := finite_equation (x-y) n (by rw [smul_sub,he,sub_self])
  let b := (localBasis S).2
  have ht : z = 0 := by
    apply (b.tensorProduct b).repr.injective
    rw [map_zero]
    ext i
    have hh := DFunLike.congr_fun (congrArg (b.tensorProduct b).repr hz) i
    rw [map_nsmul,map_zero,Finsupp.smul_apply] at hh
    exact nsmul_right_injective hn (hh.trans (smul_zero n).symm)
  exact sub_eq_zero.mp (hxy.symm.trans (by rw [ht,map_zero]))

omit [IsAddTorsionFree A] in
theorem promote_range (S : Finset A) (y : T (W S)) (hy : y ∈ LinearMap.range (canonical (W S))) :
    promote S y ∈ LinearMap.range (canonical A) := by
  obtain ⟨z,rfl⟩ := hy
  let g := lift ((gamma_quadratic A).pre (W S).subtype)
  have he : (canonical A).comp g = (promote S).comp (canonical (W S)) := by
    apply gamma_ext
    intro w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,canonical_gamma,
      show g (gamma w) = gamma w.val from lift_gamma _ _,canonical_gamma]
    rfl
  exact ⟨g z,DFunLike.congr_fun he z⟩

theorem range_eq_fixed (A : Type) [AddCommGroup A] [IsAddTorsionFree A] :
    LinearMap.range (canonical A) = fixed A := by
  apply le_antisymm (range_fixed A)
  intro x hx
  obtain ⟨S,y,hy,rfl⟩ := finite_fixed x ((mem_fixed _).mp hx)
  exact promote_range S y (free_fixed (localBasis S).2 y hy)

end Parafree.Pro.Homology.Whitehead
