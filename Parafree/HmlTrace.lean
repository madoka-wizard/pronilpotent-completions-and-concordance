module

public import Parafree.HmlSymmetric
public import Mathlib.LinearAlgebra.FreeModule.PID
import Lean.Elab.Tactic.Omega

/-!
# Recording tensors over finite subsets up to eventual equality
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Whitehead

open scoped TensorProduct

variable {A : Type} [AddCommGroup A]

abbrev W (S : Finset A) := Submodule.span ℤ (S : Set A)
abbrev Family (A : Type) [AddCommGroup A] := ∀ S : Finset A, T (W S)

/-- Equality modulo this submodule means equality on all sufficiently large finite subsets. -/
def negligible (A : Type) [AddCommGroup A] : Submodule ℤ (Family A) where
  carrier := {f | ∃ E : Finset A, ∀ S : Finset A, E ⊆ S → f S = 0}
  zero_mem' := ⟨∅,fun _ _ => rfl⟩
  add_mem' := by
    classical
    rintro f g ⟨E,hE⟩ ⟨D,hD⟩
    exact ⟨E ∪ D,fun S h => by rw [Pi.add_apply,hE S (Finset.subset_union_left.trans h),
      hD S (Finset.subset_union_right.trans h),add_zero]⟩
  smul_mem' := by
    rintro r f ⟨E,hE⟩
    exact ⟨E,fun S h => by rw [Pi.smul_apply,hE S h,smul_zero]⟩

abbrev Tails (A : Type) [AddCommGroup A] := Family A ⧸ negligible A

theorem equal_tails (f g : Family A) :
    (negligible A).mkQ f = (negligible A).mkQ g ↔
      ∃ E : Finset A, ∀ S : Finset A, E ⊆ S → f S = g S := by
  rw [← sub_eq_zero,← map_sub,show (negligible A).mkQ (f-g) = 0 ↔
    f-g ∈ negligible A from Submodule.Quotient.mk_eq_zero _]
  constructor
  · rintro ⟨E,hE⟩
    exact ⟨E,fun S h => sub_eq_zero.mp (hE S h)⟩
  · rintro ⟨E,hE⟩
    exact ⟨E,fun S h => sub_eq_zero.mpr (hE S h)⟩

open scoped Classical in
def pick (S : Finset A) (a : A) : W S := if h : a ∈ W S then ⟨a,h⟩ else 0

theorem pick_val (S : Finset A) {a : A} (h : a ∈ W S) : (pick S a).val = a := by
  simp [pick,h]

theorem pick_mem (S : Finset A) {a : A} (h : a ∈ S) : (pick S a).val = a :=
  pick_val S (Submodule.subset_span h)

theorem pick_add (S : Finset A) {a b : A} (ha : a ∈ S) (hb : b ∈ S) :
    pick S (a+b) = pick S a + pick S b := by
  apply Subtype.ext
  change (pick S (a+b)).val = (pick S a).val + (pick S b).val
  rw [pick_mem S ha,pick_mem S hb,pick_val S
    ((W S).add_mem (Submodule.subset_span ha) (Submodule.subset_span hb))]

def pair (a b : A) : Tails A :=
  (negligible A).mkQ fun S => pick S a ⊗ₜ[ℤ] pick S b

def trace (A : Type) [AddCommGroup A] : T A →ₗ[ℤ] Tails A := by
  classical
  refine TensorProduct.lift (Coeff.bilinear pair ?_ ?_)
  · intro a b x
    rw [pair,pair,pair,← map_add,equal_tails]
    refine ⟨{a,b},fun S h => ?_⟩
    rw [Pi.add_apply,pick_add S (h (by simp : a ∈ ({a,b} : Finset A)))
      (h (by simp : b ∈ ({a,b} : Finset A))),TensorProduct.add_tmul]
  · intro x a b
    rw [pair,pair,pair,← map_add,equal_tails]
    refine ⟨{a,b},fun S h => ?_⟩
    rw [Pi.add_apply,pick_add S (h (by simp : a ∈ ({a,b} : Finset A)))
      (h (by simp : b ∈ ({a,b} : Finset A))),TensorProduct.tmul_add]

theorem trace_tmul (a b : A) : trace A (a ⊗ₜ[ℤ] b) = pair a b := rfl

def promote (S : Finset A) : T (W S) →ₗ[ℤ] T A := TensorProduct.map (W S).subtype (W S).subtype

theorem represents (x : T A) :
    ∃ (f : Family A) (E : Finset A), trace A x = (negligible A).mkQ f ∧
      trace A (swap A x) = (negligible A).mkQ (fun S => swap (W S) (f S)) ∧
      ∀ S : Finset A, E ⊆ S → promote S (f S) = x := by
  classical
  induction x using TensorProduct.induction_on with
  | zero =>
    exact ⟨0,∅,map_zero _ |>.trans (map_zero _).symm,by simp; rfl,fun _ _ => map_zero _⟩
  | add x y hx hy =>
    obtain ⟨f,E,hf,hf',he⟩ := hx
    obtain ⟨g,D,hg,hg',hd⟩ := hy
    refine ⟨f+g,E ∪ D,by rw [map_add,hf,hg,map_add],?_,fun S h => ?_⟩
    · rw [map_add,map_add,hf',hg',← map_add]
      exact congrArg (negligible A).mkQ (funext fun S => (map_add (swap (W S)) _ _).symm)
    · rw [Pi.add_apply,map_add,he _ (Finset.subset_union_left.trans h),
        hd _ (Finset.subset_union_right.trans h)]
  | tmul a b =>
    refine ⟨fun S => pick S a ⊗ₜ[ℤ] pick S b,{a,b},rfl,rfl,fun S h => ?_⟩
    change (pick S a).val ⊗ₜ[ℤ] (pick S b).val = _
    rw [pick_mem S (h (by simp : a ∈ ({a,b} : Finset A))),
      pick_mem S (h (by simp : b ∈ ({a,b} : Finset A)))]

end Parafree.Pro.Homology.Whitehead
