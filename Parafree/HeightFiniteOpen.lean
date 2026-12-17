module

public import Parafree.HeightObservation
public import Parafree.Transversal
import Lean.Elab.Tactic.Omega

/-!
# An open subgroup containing the two marked elements suffices
-/

@[expose] public section

namespace Parafree.Height

universe u v

open Fractions

variable {G : Type u} [Group G] {Q : Type u} [Group Q] {p r : ℕ}
    {χ : G →* Multiplicative ℤ} {b t x y : G}
    {M : Type v} [Group M] {ι : M →* G}

open Dehn.Extension

theorem finite_preimage (C : Subgroup G) [C.FiniteIndex] (ι : M →* G) :
    (C.comap ι).FiniteIndex := by
  apply Subgroup.finiteIndex_iff.mpr
  have hh : C.relIndex ⊤ ≠ 0 := by
    simpa using Subgroup.finiteIndex_iff.mp (inferInstance : C.FiniteIndex)
  simpa using Subgroup.relIndex_comap_ne_zero ι hh

theorem finite_component [Group.FG M] {C : Subgroup G} [C.FiniteIndex] (hp : p.Prime)
    (hl : Lifts C p) {hb' : b ∈ C} {t : C}
    (h₁ : Distinguishes p (⟨b,hb'⟩ : C) t) (h₂ : Distinguishes p t ⟨b,hb'⟩)
    (hb : χ b = 1) (hi : ∀ i, χ (ι i) = 1) :
    {z | ∃ g ∈ C, χ g = z ∧ ∃ x : M, ι x = g * b * g⁻¹}.Finite := by
  let _ := finite_preimage C ι
  let e : C.comap ι →* C := (ι.comp (C.comap ι).subtype).codRestrict C (fun x => x.property)
  have he : ∀ i, (χ.comp C.subtype) (e i) = 1 := fun i => hi _
  refine (finite_open hp hl h₁ h₂ hb he).subset ?_
  rintro _ ⟨g,hg,rfl,x,hx⟩
  have hm : x ∈ C.comap ι := by
    change ι x ∈ C
    rw [hx];exact C.mul_mem (C.mul_mem hg hb') (C.inv_mem hg)
  exact ⟨⟨g,hg⟩,rfl,⟨x,hm⟩,Subtype.ext hx⟩

theorem finite_cosets [Group.FG M] {C : Subgroup G} [C.FiniteIndex] (hp : p.Prime)
    (hl : Lifts C p) {hb' : b ∈ C} {t : C}
    (h₁ : Distinguishes p (⟨b,hb'⟩ : C) t) (h₂ : Distinguishes p t ⟨b,hb'⟩)
    (hb : χ b = 1) (hi : ∀ i, χ (ι i) = 1) : (values χ b ι).Finite := by
  let f (z : G ⧸ C) := (MulAut.conj (repr C z)⁻¹).toMonoidHom.comp ι
  let B (z : G ⧸ C) := {u | ∃ g ∈ C, χ g = u ∧ ∃ x : M, f z x = g * b * g⁻¹}
  have hB (z : G ⧸ C) : (B z).Finite := by
    apply finite_component (ι := f z) hp hl h₁ h₂ hb
    intro i
    change χ ((repr C z)⁻¹ * ι i * ((repr C z)⁻¹)⁻¹) = 1
    rw [map_mul,map_mul,hi,mul_one,map_inv χ ((repr C z)⁻¹),mul_inv_cancel]
  apply (Set.finite_iUnion (fun z => (hB z).image (fun t => χ (repr C z)*t))).subset
  rintro _ ⟨g,rfl,i,hi'⟩
  let z : G ⧸ C := QuotientGroup.mk g
  let r := repr C z
  have hm : r⁻¹*g ∈ C := QuotientGroup.eq.mp (mk_repr C z)
  refine Set.mem_iUnion.mpr ⟨z,χ (r⁻¹*g),⟨_,hm,rfl,i,?_⟩,?_⟩
  · change r⁻¹ * ι i * (r⁻¹)⁻¹ = _
    rw [hi',mul_inv_rev r⁻¹]
    simp only [mul_assoc]
  change χ r * χ (r⁻¹*g) = _
  rw [← map_mul,mul_inv_cancel_left]

end Parafree.Height
