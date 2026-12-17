module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Data.Finset.Basic
import Lean.Elab.Tactic.Omega

/-!
# Clearing left denominators inside a division ring
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {D : Type v} [DivisionRing D] {S : Subring D} {x y : D}


def LeftOre (S : Subring D) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, b ≠ 0 → ∃ x ∈ S, x ≠ 0 ∧ ∃ y ∈ S, x*a = y*b

def Left (S : Subring D) (x : D) : Prop :=
  ∃ b ∈ S, b ≠ 0 ∧ b*x ∈ S

theorem Left.of_mem (hx : x ∈ S) : Left S x :=
  ⟨1,S.one_mem,one_ne_zero,by rwa [one_mul]⟩

theorem LeftOre.common (h : LeftOre S) {a b : D} (ha : a ∈ S) (ha' : a ≠ 0)
    (hb : b ∈ S) (hb' : b ≠ 0) :
    ∃ c ∈ S, c ≠ 0 ∧ (∃ u ∈ S, c = u*a) ∧ ∃ v ∈ S, c = v*b := by
  obtain ⟨u,hu,hu',v,hv,he⟩ := h a ha b hb hb'
  exact ⟨u*a,S.mul_mem hu ha,mul_ne_zero hu' ha',⟨u,hu,rfl⟩,v,hv,he⟩

theorem LeftOre.pair (h : LeftOre S) (hx : Left S x) (hy : Left S y) :
    ∃ b ∈ S, b ≠ 0 ∧ b*x ∈ S ∧ b*y ∈ S := by
  obtain ⟨a,ha,ha',hax⟩ := hx
  obtain ⟨b,hb,hb',hby⟩ := hy
  obtain ⟨c,hc,hc',⟨u,hu,heu⟩,v,hv,hev⟩ := h.common ha ha' hb hb'
  exact ⟨c,hc,hc',by rw [heu,mul_assoc];exact S.mul_mem hu hax,
    by rw [hev,mul_assoc];exact S.mul_mem hv hby⟩

theorem Left.add (h : LeftOre S) (hx : Left S x) (hy : Left S y) : Left S (x+y) := by
  obtain ⟨b,hb,hb',hu,hv⟩ := h.pair hx hy
  exact ⟨b,hb,hb',by rw [mul_add];exact S.add_mem hu hv⟩

theorem Left.neg (hx : Left S x) : Left S (-x) := by
  obtain ⟨b,hb,hb',hu⟩ := hx
  exact ⟨b,hb,hb',by rw [mul_neg];exact S.neg_mem hu⟩

theorem Left.inv (hx : Left S x) : Left S x⁻¹ := by
  by_cases hn : x = 0
  · rw [hn,inv_zero]; exact .of_mem S.zero_mem
  obtain ⟨b,hb,hb',hu⟩ := hx
  exact ⟨b*x,hu,mul_ne_zero hb' hn,by rwa [mul_inv_cancel_right₀ hn]⟩

theorem Left.mul (h : LeftOre S) (hx : Left S x) (hy : Left S y) : Left S (x*y) := by
  obtain ⟨a,ha,ha',hax⟩ := hx
  obtain ⟨b,hb,hb',hby⟩ := hy
  obtain ⟨u,hu,hu',v,hv,he⟩ := h _ hax _ hb hb'
  refine ⟨u*a,S.mul_mem hu ha,mul_ne_zero hu' ha',?_⟩
  rw [← mul_assoc,mul_assoc u a x,he,mul_assoc]
  exact S.mul_mem hv hby

theorem LeftOre.clear (h : LeftOre S) (hx : x ∈ Subfield.closure (S : Set D)) :
    Left S x := by
  induction hx using Subfield.closure_induction with
  | mem x hx => exact .of_mem hx
  | one => exact .of_mem S.one_mem
  | add _ _ _ _ h₁ h₂ => exact .add h h₁ h₂
  | neg _ _ h₁ => exact .neg h₁
  | inv _ _ h₁ => exact .inv h₁
  | mul _ _ _ _ h₁ h₂ => exact .mul h h₁ h₂

theorem LeftOre.clear_finset (h : LeftOre S) (A : Finset D)
    (ha : ∀ x ∈ A, Left S x) : ∃ b ∈ S, b ≠ 0 ∧ ∀ x ∈ A, b*x ∈ S := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1,S.one_mem,one_ne_zero,by simp⟩
  | @insert x A _ ih =>
    obtain ⟨a,ha₁,ha₂,hax⟩ := ha x (Finset.mem_insert_self _ _)
    obtain ⟨b,hb,hb',hby⟩ := ih (fun y hy => ha y (Finset.mem_insert_of_mem hy))
    obtain ⟨c,hc,hc',⟨u,hu,heu⟩,v,hv,hev⟩ := h.common ha₁ ha₂ hb hb'
    refine ⟨c,hc,hc',fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [heu,mul_assoc];exact S.mul_mem hu hax
    rw [hev,mul_assoc];exact S.mul_mem hv (hby y hy)

theorem leftOre_range {R : Type u} [Ring R] (f : R →+* D) (hf : Function.Injective f)
    (ho : ∀ a b : R, b ≠ 0 → ∃ x y : R, x ≠ 0 ∧ x*a = y*b) : LeftOre f.range := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hn
  obtain ⟨x,y,hx,he⟩ := ho a b (by rintro rfl;exact hn f.map_zero)
  exact ⟨f x,⟨x,rfl⟩,fun e => hx (hf (e.trans f.map_zero.symm)),
    f y,⟨y,rfl⟩,by rw [← map_mul,← map_mul,he]⟩

end Parafree.Fractions
