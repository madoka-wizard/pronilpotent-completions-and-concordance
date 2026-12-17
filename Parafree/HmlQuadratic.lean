module

public import Parafree.HmlTensor
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

/-!
# Whitehead quadratic maps and the universal group by generators and relations
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Whitehead

open Finsupp

variable {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]

def cross (q : A → B) (a b : A) := q (a+b) - q a - q b

/-- Whitehead's convention. The cross effect is biadditive by symmetry. -/
structure Quadratic (q : A → B) : Prop where
  neg (a : A) : q (-a) = q a
  add (a b c : A) : cross q (a+b) c = cross q a c + cross q b c

variable {q : A → B}

theorem symm (q : A → B) (a b : A) : cross q a b = cross q b a := by
  rw [cross,cross,add_comm a b]
  abel

def Quadratic.polar (h : Quadratic q) : A →ₗ[ℤ] A →ₗ[ℤ] B :=
  Coeff.bilinear (cross q) h.add fun a b c => by
    rw [symm q a,h.add,symm q b,symm q c]

theorem Quadratic.zero (h : Quadratic q) : q 0 = 0 := by
  have he : cross q 0 0 = 0 := by
    change h.polar 0 0 = 0
    rw [map_zero]
  simpa only [cross,zero_add,sub_self,zero_sub,neg_eq_zero] using he

theorem Quadratic.diag (h : Quadratic q) (a : A) : cross q a a = q a + q a := by
  have he : -(cross q a a) = cross q a (-a) := (map_neg (h.polar a) a).symm
  apply neg_injective
  rw [he,cross,add_neg_cancel,h.zero,h.neg]
  abel

theorem Quadratic.pre (h : Quadratic q) (f : D →ₗ[ℤ] A) : Quadratic (q ∘ f) where
  neg a := by simp only [Function.comp_apply,map_neg,h.neg]
  add a b c := by
    have hc (x y : D) : cross (q ∘ f) x y = cross q (f x) (f y) := by
      simp only [cross,Function.comp_apply,map_add]
    rw [hc,hc,hc,map_add,h.add]

theorem Quadratic.post (h : Quadratic q) (f : B →ₗ[ℤ] D) : Quadratic (f ∘ q) where
  neg a := by simp only [Function.comp_apply,h.neg]
  add a b c := by
    have hc (x y : A) : cross (f ∘ q) x y = f (cross q x y) := by
      simp only [cross,Function.comp_apply,map_sub]
    rw [hc,hc,hc,h.add,map_add]

abbrev symbol (a : A) := Finsupp.single a (1 : ℤ)

def relations (A : Type) [AddCommGroup A] : Submodule ℤ (A →₀ ℤ) :=
  Submodule.span ℤ ((Set.range fun a : A => symbol (-a) - symbol a) ∪
    Set.range (fun t : A × A × A =>
      cross symbol (t.1+t.2.1) t.2.2 - (cross symbol t.1 t.2.2 + cross symbol t.2.1 t.2.2)))

abbrev Gamma (A : Type) [AddCommGroup A] := (A →₀ ℤ) ⧸ relations A

def gamma (a : A) : Gamma A := (relations A).mkQ (symbol a)

theorem map_cross (f : B →ₗ[ℤ] D) (q : A → B) (a b : A) :
    f (cross q a b) = cross (f ∘ q) a b := by simp only [cross,map_sub,Function.comp_apply]

theorem gamma_quadratic (A : Type) [AddCommGroup A] : Quadratic (gamma (A := A)) where
  neg a := Submodule.Quotient.eq _ |>.mpr
    (Submodule.subset_span (Or.inl ⟨a,rfl⟩))
  add a b c := by
    let f := (relations A).mkQ
    have he : f (cross symbol (a+b) c - (cross symbol a c + cross symbol b c)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.subset_span (Or.inr ⟨(a,b,c),rfl⟩))
    rw [map_sub,map_add,map_cross,map_cross,map_cross,sub_eq_zero] at he
    exact he

omit [AddCommGroup A] in
theorem comb_sym (q : A → B) : linearCombination ℤ q ∘ symbol = q :=
  funext fun a => by rw [Function.comp_apply,symbol,linearCombination_single,one_smul]

theorem relations_le (h : Quadratic q) :
    relations A ≤ LinearMap.ker (linearCombination ℤ q) := by
  apply Submodule.span_le.mpr
  rintro _ (⟨a,rfl⟩|⟨⟨a,b,c⟩,rfl⟩)
  · simp only [SetLike.mem_coe,LinearMap.mem_ker,map_sub,symbol,linearCombination_single,
      h.neg,sub_self]
  · change linearCombination ℤ q (cross symbol (a+b) c -
      (cross symbol a c + cross symbol b c)) = 0
    rw [map_sub,map_add,map_cross,map_cross,map_cross,comb_sym,h.add,sub_self]

def lift (h : Quadratic q) : Gamma A →ₗ[ℤ] B :=
  (relations A).liftQ (linearCombination ℤ q) (relations_le h)

theorem lift_gamma (h : Quadratic q) (a : A) : lift h (gamma a) = q a :=
  congrFun (comb_sym q) a

theorem gamma_ext {f g : Gamma A →ₗ[ℤ] B} (h : ∀ a, f (gamma a) = g (gamma a)) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (relations A).mkQ_surjective x
  exact DFunLike.congr_fun
    ((Finsupp.basisSingleOne (R := ℤ) (ι := A)).ext
      (f₁ := f.comp (relations A).mkQ) (f₂ := g.comp (relations A).mkQ) h) v

theorem universal (h : Quadratic q) : ∃! f : Gamma A →ₗ[ℤ] B, ∀ a, f (gamma a) = q a :=
  ⟨lift h,lift_gamma h,fun _ hf => gamma_ext fun a => (hf a).trans (lift_gamma h a).symm⟩

end Parafree.Pro.Homology.Whitehead
