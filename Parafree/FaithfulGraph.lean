module

public import Parafree.FiniteGraph
import Lean.Elab.Tactic.Omega

/-!
# Faithfulness of the homogeneous expansion and extension to fractions
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


variable {J : Subgroup G} {Γ : Type w} [AddCommGroup Γ]

open HahnSeries

namespace Layer

variable [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {L : Layer H J Γ} {X Y : D⟦Γ⟧}

noncomputable local instance : DivisionRing (D⟦Γ⟧) := Skew.division Γ D

omit [IsOrderedAddMonoid Γ] in
theorem Base.other (h : L.Base σ x X) {t : G} (ht : t ∈ J) :
    Outside σ H ((x - X.coeff (L.deg t))*σ t⁻¹) := by
  induction h with
  | zero =>
    rw [coeff_zero,sub_zero,zero_mul];exact .zero
  | @term a g hg ha =>
    by_cases he : L.deg t = L.deg g
    · rw [coeff_single,if_pos he,sub_self,zero_mul]
      exact .zero
    rw [coeff_single,if_neg he,sub_zero,mul_assoc,← map_mul]
    exact .term ha (fun h => he ((L.eq hg ht).mpr h).symm)
  | add _ _ h₁ h₂ =>
    rw [coeff_add,add_sub_add_comm,add_mul]
    exact .add h₁ h₂

variable [H.Normal]

omit [IsOrderedAddMonoid Γ] in
theorem Base.zero_iff (hi : Independent σ H) (h : L.Base σ x X) : x = 0 ↔ X = 0 := by
  constructor
  · intro hx
    subst x
    ext n
    have hc : L.Hom (Coeff.full σ H) n (X.coeff n) := h.good n
    rcases hc with he | ⟨t,ht,rfl,hc⟩
    · exact he
    have ho := h.other ht
    rw [zero_sub,neg_mul] at ho
    have he := hi _ ((hull σ H).neg_mem hc) ho
    exact (mul_eq_zero.mp (neg_eq_zero.mp he)).resolve_right (act_ne_zero σ _)
  intro hX
  subst X
  obtain ⟨S,hS⟩ := h.sum
  simpa only [coeff_zero,Finset.sum_const_zero] using (hS S (Finset.Subset.refl _)).symm

def bridge (L : Layer H J Γ) (hi : Independent σ H) (hv : VirtAb (G ⧸ H)) :
    Bridge (polynomials σ H J) (D⟦Γ⟧) where
  rel := L.Base σ
  dom _ _ := Base.dom
  onto _ := L.onto
  zero := .zero
  one := Base.one L σ
  add := Base.add
  neg := Base.neg
  mul := Base.mul
  eq_zero := Base.zero_iff hi
  ore := poly_ore _ hi hv

end Layer

end Parafree.Fractions
