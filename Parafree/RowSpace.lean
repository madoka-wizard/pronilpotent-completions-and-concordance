module

public import Parafree.LeftFractions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Lean.Elab.Tactic.Omega

/-!
# Clearing denominators in a span with arbitrarily many generators
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w z

open Finsupp Submodule

variable {I : Type u} {R : Type v} [Ring R] {D : Type w} [DivisionRing D]


noncomputable def transport (f : R →+* D) (v : I →₀ R) : I →₀ D :=
  v.mapRange f f.map_zero

theorem transport_apply (f : R →+* D) (v : I →₀ R) (i : I) :
    transport f v i = f (v i) := mapRange_apply

theorem transport_inj {f : R →+* D} (hi : Function.Injective f) :
    Function.Injective (transport (I := I) f) := by
  intro x y he
  ext i
  apply hi
  rw [← transport_apply,← transport_apply,he]

theorem transport_smul (f : R →+* D) (r : R) (x : I →₀ R) :
    transport f (r • x) = f r • transport f x := by
  ext i
  simp [transport_apply,smul_eq_mul]

theorem transport_add (f : R →+* D) (x y : I →₀ R) :
    transport f (x+y) = transport f x + transport f y := by
  ext i
  simp [transport_apply]

theorem transport_single (f : R →+* D) (i : I) (r : R) :
    transport f (single i r) = single i (f r) := by
  classical
  ext j
  simp [transport_apply,single_apply,apply_ite f]

theorem transport_fraction {f : R →+* D} (hf : ∀ a, Left f.range a)
    {S : Set (I →₀ R)} {v : I →₀ D} (hv : v ∈ span D (transport f '' S)) :
    ∃ b ∈ f.range, b ≠ 0 ∧ ∃ c ∈ span R S, b • v = transport f c := by
  have clear (b z : D) (hb : b ≠ 0) :
      ∃ a ∈ f.range, a ≠ 0 ∧ ∃ r : R, a*z = f r * b := by
    obtain ⟨a,ha,ha',r,hr⟩ := hf (z*b⁻¹)
    refine ⟨a,ha,ha',r,?_⟩
    rw [hr,← mul_assoc,inv_mul_cancel_right₀ hb]
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x,hx,rfl⟩ := hx
    exact ⟨1,one_mem _,one_ne_zero,x,subset_span hx,one_smul _ _⟩
  | zero =>
    exact ⟨1,one_mem _,one_ne_zero,0,zero_mem _,by
      ext i
      simp [transport_apply]⟩
  | add v w _ _ ih ih' =>
    obtain ⟨a,ha,ha',x,hx,he⟩ := ih
    obtain ⟨b,hb,hb',y,hy,he'⟩ := ih'
    obtain ⟨d,hd,hd',r,hr⟩ := clear b a hb'
    obtain ⟨t,ht⟩ := hd
    refine ⟨d*a,mul_mem (show d ∈ f.range from ⟨t,ht⟩) ha,mul_ne_zero hd' ha',t • x + r • y,
      add_mem (smul_mem _ _ hx) (smul_mem _ _ hy),?_⟩
    rw [smul_add,transport_add,transport_smul,transport_smul,ht,← he,← he',
      smul_smul,smul_smul,hr]
  | smul z v _ ih =>
    obtain ⟨b,_,hb,x,hx,he⟩ := ih
    obtain ⟨a,ha,ha',r,hr⟩ := clear b z hb
    refine ⟨a,ha,ha',r • x,smul_mem _ _ hx,?_⟩
    rw [transport_smul,← he,smul_smul,smul_smul,hr]

theorem transport_mem {f : R →+* D} (hi : Function.Injective f)
    (hf : ∀ a, Left f.range a) {S : Set (I →₀ R)} {v : I →₀ R}
    (hv : transport f v ∈ span D (transport f '' S)) :
    ∃ b : R, b ≠ 0 ∧ b • v ∈ span R S := by
  obtain ⟨_,⟨b,rfl⟩,hb,c,hc,he⟩ := transport_fraction hf hv
  have he' : b • v = c := transport_inj hi ((transport_smul _ _ _).trans he)
  exact ⟨b,fun h => hb (by rw [h,map_zero]),he'.symm ▸ hc⟩

theorem functional_not_mem {V : Type u} [AddCommGroup V] [Module D V]
    {S : Submodule D V} {x : V} (hx : x ∉ S) :
    ∃ L : V →ₗ[D] D, (∀ y ∈ S, L y = 0) ∧ L x ≠ 0 := by
  let e := Module.Basis.ofVectorSpace D (V ⧸ S)
  have hn : e.repr (S.mkQ x) ≠ 0 :=
    fun h => hx ((Submodule.Quotient.mk_eq_zero S).mp (e.repr.injective (h.trans e.repr.map_zero.symm)))
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hn
  let f := (Finsupp.lapply i).comp (e.repr.toLinearMap.comp S.mkQ)
  refine ⟨f,fun y hy => ?_,hi⟩
  have hz : S.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hy
  simp [f,hz]

end Parafree.Fractions
