module

public import Parafree.HmlGamma
public import Parafree.HmlSequence
import Lean.Elab.Tactic.Omega

/-!
# Rational dimensions of the second homology group and its quadratic group
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Whitehead

open Cardinal Finsupp Simultaneous Surface
open Parafree.Pro.Homology.Family
open scoped TensorProduct

variable {A : Type} [AddCommGroup A]

abbrev Rationalize (D : Type) [AddCommGroup D] := ℚ ⊗[ℤ] D
abbrev Large (D : Type) [AddCommGroup D] := Nonempty (Module.Basis Bits ℚ (Rationalize D))

theorem rat_bound (hA : #A ≤ Simultaneous.continuum) :
    #(Rationalize A) ≤ Simultaneous.continuum := by
  let f : ℚ × A → Rationalize A := fun u => u.1 ⊗ₜ[ℤ] u.2
  have hs : Function.Surjective (linearCombination ℤ f) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0,map_zero _⟩
    | add x y hx hy =>
      obtain ⟨v,rfl⟩ := hx
      obtain ⟨w,rfl⟩ := hy
      exact ⟨v+w,map_add _ _ _⟩
    | tmul a b => exact ⟨single (a,b) 1,by rw [linearCombination_single,one_smul]⟩
  have hq : #ℚ ≤ ℵ₀ := mk_le_aleph0_iff.mpr countable_rat
  exact (mk_le_of_surjective hs).trans (finsupp_bound
    (mk_times uncountable.le (hq.trans uncountable.le) hA) (mk_int.le.trans uncountable.le))

theorem large (hA : #A ≤ Simultaneous.continuum) (w : Bits → A)
    (h : ∀ i j, i ≠ j → ∃ f : A →ₗ[ℤ] ℚ, f (w i) ≠ f (w j)) : Large A := by
  have hi : Function.Injective (fun i => (1 : ℚ) ⊗ₜ[ℤ] w i) := by
    intro i j he
    by_contra hn
    obtain ⟨f,hf⟩ := h i j hn
    let u := Coeff.bilinear (fun (t : ℚ) (x : A) => t * f x)
      (fun a b x => add_mul a b (f x)) (fun t x y => by rw [map_add,mul_add])
    have he' : (1 : ℚ) * f (w i) = 1 * f (w j) := congrArg (TensorProduct.lift u) he
    exact hf (by simpa only [one_mul] using he')
  have hc : #(Rationalize A) = Simultaneous.continuum :=
    le_antisymm (rat_bound hA) (mk_le_of_injective hi)
  let b := Module.Basis.ofVectorSpace ℚ (Rationalize A)
  let I := ↥(Module.Basis.ofVectorSpaceIndex ℚ (Rationalize A))
  have he : #(I →₀ ℚ) = Simultaneous.continuum := (mk_congr b.repr.toEquiv.symm).trans hc
  have hq : #ℚ ≤ ℵ₀ := mk_le_aleph0_iff.mpr countable_rat
  have hi' : #I = #Bits := by
    apply le_antisymm
    · exact (mk_le_of_injective b.injective).trans hc.le
    · by_contra! hlt
      exact (not_lt_of_ge he.ge) (lt_of_le_of_lt
        (finsupp_bound (le_max_left #I ℵ₀) (hq.trans (le_max_right #I ℵ₀)))
        (max_lt hlt uncountable))
  obtain ⟨e⟩ := Cardinal.eq.mp hi'
  exact ⟨b.reindex e⟩

theorem large_pair (hA : #A ≤ Simultaneous.continuum) (h : Sequence A) :
    Large A ∧ Large (Gamma A) := by
  classical
  obtain ⟨_,q,_,_,hq⟩ := h
  choose w hw using fun i : Bits => hq (single i 1)
  let l := fun i : Bits => (Finsupp.lapply i).comp q
  have hi (i : Bits) : l i (w i) = 1 := by
    change q (w i) i = 1
    rw [hw,Finsupp.single_eq_same]
  have hj (i j : Bits) (hij : i ≠ j) : l i (w j) = 0 := by
    change q (w j) i = 0
    rw [hw,Finsupp.single_eq_of_ne hij]
  constructor
  · apply large hA w
    intro i j hij
    exact ⟨l i,by rw [hi,hj i j hij]; exact one_ne_zero⟩
  have hG : #(Gamma A) ≤ Simultaneous.continuum := (mk_le_of_surjective
    (relations A).mkQ_surjective).trans (finsupp_bound hA (mk_int.le.trans uncountable.le))
  apply large hG (gamma ∘ w)
  intro i j hij
  let u := Coeff.bilinear (fun x y => l i x * l i y) (fun x y a => by rw [map_add,add_mul])
    (fun x a b => by rw [map_add,mul_add])
  refine ⟨lift (quadratic_bilin u),?_⟩
  rw [Function.comp_apply,Function.comp_apply,lift_gamma,lift_gamma]
  change l i (w i) * l i (w i) ≠ l i (w j) * l i (w j)
  rw [hi,hj i j hij,mul_one,mul_zero]
  exact one_ne_zero

theorem second_and_gamma (α : Type) [Countable α] [Nontrivial α] :
    let A := second ℤ (P α)
    IsAddTorsionFree (Gamma A) ∧ Large A ∧ Large (Gamma A) := by
  have : IsAddTorsionFree (second ℤ (P α)) := second_torsionFree
    (e := MonoidHom.id _) Function.injective_id (Surface.trivial ℤ _)
  exact ⟨gamma_tf _,large_pair (second_bound α) (integral α)⟩

end Parafree.Pro.Homology.Whitehead
