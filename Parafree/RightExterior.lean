module

public import Parafree.CosetSlices
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.GroupTheory.Index
import Lean.Elab.Tactic.Omega

/-!
# Right invariance of the complementary coset space for a finite-index subgroup
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


open Submodule

def outsideSpace (σ : G →* D) (H : Subgroup G) : Submodule (hull σ H) D where
  carrier := {x | Outside σ H x}
  zero_mem' := Exterior.zero
  add_mem' := Exterior.add
  smul_mem' := fun c _ h => Exterior.scale h (show c.val ∈ (hull σ H).toSubring from c.property)

theorem outside_finite (σ : G →* D) (H : Subgroup G) [H.FiniteIndex] :
    Module.Finite (hull σ H) (outsideSpace σ H) := by
  let e (q : G ⧸ H) := σ (Quotient.out q)⁻¹
  let V := span (hull σ H) (Set.range e)
  have he (g : G) : σ g ∈ V := by
    let q : G ⧸ H := ↑g⁻¹
    have hh : g * Quotient.out q ∈ H := by
      have hq : (↑(g⁻¹) : G ⧸ H) = ↑(Quotient.out q) := (Quotient.out_eq q).symm
      simpa using QuotientGroup.eq.mp hq
    have h₁ : e q ∈ V := subset_span ⟨q,rfl⟩
    have h₂ := V.smul_mem (⟨σ _,in_hull hh⟩ : hull σ H) h₁
    change σ (g * Quotient.out q) * σ (Quotient.out q)⁻¹ ∈ V at h₂
    simpa only [← map_mul, mul_inv_cancel_right] using h₂
  have hle : outsideSpace σ H ≤ V := by
    intro x hx
    change Outside σ H x at hx
    induction hx with
    | zero => exact V.zero_mem
    | @term a g ha _ => exact V.smul_mem (⟨a,ha⟩ : hull σ H) (he g)
    | add _ _ h₁ h₂ => exact V.add_mem h₁ h₂
  have : Module.Finite (hull σ H) V := Module.Finite.span_of_finite _ (Set.finite_range _)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

theorem stable_inverse (K : Subfield D) (V : Submodule K D) [Module.Finite K V]
    {z : D} (h : ∀ a ∈ V, a*z ∈ V) : ∀ a ∈ V, a*z⁻¹ ∈ V := by
  by_cases hn : z = 0
  · intro a _
    rw [hn,inv_zero,mul_zero]
    exact V.zero_mem
  let f : V →ₗ[K] V :=
    { toFun := fun a => ⟨_,h _ a.property⟩
      map_add' := fun _ _ => Subtype.ext (add_mul _ _ _)
      map_smul' := fun _ _ => Subtype.ext (smul_mul_assoc _ _ _) }
  have hi : Function.Injective f :=
    fun a b he => Subtype.ext (mul_right_cancel₀ hn (congrArg Subtype.val he))
  intro a ha
  obtain ⟨b,hb⟩ := (LinearMap.injective_iff_surjective.mp hi) ⟨a,ha⟩
  have e : b.val*z = a := congrArg Subtype.val hb
  rw [← e,mul_inv_cancel_right₀ hn]
  exact b.property

theorem Exterior.right [H.FiniteIndex] (h : Outside σ H x) (hy : y ∈ hull σ H) :
    Outside σ H (x*y) := by
  unfold hull at hy
  induction hy using Subfield.closure_induction generalizing x with
  | mem y hy =>
    obtain ⟨g,hg,rfl⟩ := hy
    induction h with
    | zero => rw [zero_mul]; exact .zero
    | @term a t ha ht =>
      rw [mul_assoc,← map_mul]
      exact .term ha (fun e => ht ((H.mul_mem_cancel_right hg).mp e))
    | add _ _ h₁ h₂ => rw [add_mul]; exact .add h₁ h₂
  | one => rwa [mul_one]
  | add _ _ _ _ h₁ h₂ => rw [mul_add];exact .add (h₁ h) (h₂ h)
  | neg _ _ ih => rw [mul_neg];exact (ih h).neg
  | inv z _ ih =>
    let _ := outside_finite σ H
    exact stable_inverse _ (outsideSpace σ H) (z := z) (fun _ hx => ih hx) x h
  | mul _ _ _ _ h₁ h₂ => rw [← mul_assoc];exact h₂ (h₁ h)

end Parafree.Fractions
