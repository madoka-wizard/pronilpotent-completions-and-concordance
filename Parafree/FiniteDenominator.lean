module

public import Parafree.PolyOpposite
public import Parafree.RightExterior
import Lean.Elab.Tactic.Omega

/-!
# One right denominator from a prescribed finite-index subgroup
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


variable [H.Normal] [H.FiniteIndex] {N : Subgroup G} [N.Normal]

theorem finite_hull (H : Subgroup G) [H.Normal] [H.FiniteIndex]
    (hx : x ∈ hull σ ⊤) : Poly σ H ⊤ x := by
  let q := QuotientGroup.mk' H
  choose t ht using QuotientGroup.mk'_surjective H
  let V := Submodule.span (hull σ H) (Set.range fun i => σ (t i))
  have he (z : D) : Poly σ H ⊤ z ↔ z ∈ V := by
    refine mem_poly_iff (t := t) (fun _ => Subgroup.mem_top _) ?_
    intro g _
    refine ⟨q g,(QuotientGroup.eq_one_iff _).mp ?_⟩
    change q (g*(t (q g))⁻¹) = 1
    rw [map_mul,map_inv,show q (t (q g)) = q g from ht _,mul_inv_cancel]
  have hf : Module.Finite (hull σ H) V := Module.Finite.span_of_finite _ (Set.finite_range _)
  unfold hull at hx
  induction hx using Subfield.closure_induction with
  | mem _ h => obtain ⟨g,hg,rfl⟩ := h;exact .act hg
  | one => exact .scalar (one_mem _)
  | add _ _ _ _ ih ih' => exact .add ih ih'
  | neg _ _ ih => exact ih.neg
  | mul _ _ _ _ ih ih' => exact ih.mul ih'
  | inv z hz ih =>
    have hh := stable_inverse (hull σ H) V (z := z) (fun a ha =>
      (he _).mp (((he _).mpr ha).mul ih)) 1 ((he _).mp (.scalar (one_mem _)))
    rw [one_mul] at hh
    exact (he _).mpr hh

theorem denominator (ho : RightOre (polynomials σ N H)) (hx : x ∈ hull σ ⊤) :
    ∃ b, Poly σ N H b ∧ b ≠ 0 ∧ Poly σ N ⊤ (x*b) := by
  have hh := finite_hull H hx
  clear hx
  induction hh with
  | zero => exact ⟨1,.scalar (one_mem _),one_ne_zero,by rw [zero_mul];exact .zero⟩
  | @single t a ht ha =>
    obtain ⟨b,hb,hb',ha'⟩ := ho.clear (poly_closure (conj_mem t⁻¹ ha))
    refine ⟨b,hb,hb',?_⟩
    rw [move_back,mul_assoc]
    exact (Poly.mono ha' le_top).left ht
  | add _ _ ih ih' =>
    obtain ⟨a,ha,ha',hu⟩ := ih
    obtain ⟨b,hb,hb',hv⟩ := ih'
    obtain ⟨c,hc,hc',⟨u,h₁,h₁'⟩,v,h₂,h₂'⟩ := ho.common ha ha' hb hb'
    refine ⟨c,hc,hc',?_⟩
    rw [add_mul]
    exact .add (by rw [h₁',← mul_assoc];exact hu.mul (Poly.mono h₁ le_top))
      (by rw [h₂',← mul_assoc];exact hv.mul (Poly.mono h₂ le_top))

theorem common_denominator (ho : RightOre (polynomials σ N H))
    (S : Finset D) (hs : ∀ a ∈ S, a ∈ hull σ ⊤) :
    ∃ b, Poly σ N H b ∧ b ≠ 0 ∧ ∀ a ∈ S, Poly σ N ⊤ (a*b) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,.scalar (one_mem _),one_ne_zero,by simp⟩
  | insert x S _ ih =>
    obtain ⟨a,ha,ha',hu⟩ := denominator ho (hs x (Finset.mem_insert_self _ _))
    obtain ⟨b,hb,hb',hv⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    obtain ⟨c,hc,hc',⟨u,h₁,h₁'⟩,v,h₂,h₂'⟩ := ho.common ha ha' hb hb'
    refine ⟨c,hc,hc',fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [h₁',← mul_assoc];exact hu.mul (Poly.mono h₁ le_top)
    rw [h₂',← mul_assoc];exact (hv y hy).mul (Poly.mono h₂ le_top)

end Parafree.Fractions
