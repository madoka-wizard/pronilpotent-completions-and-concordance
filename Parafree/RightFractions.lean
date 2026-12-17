module

public import Parafree.LeftFractions
import Lean.Elab.Tactic.Omega

/-!
# Clearing right denominators inside a division ring
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {D : Type v} [DivisionRing D] {S : Subring D} {x y : D}


def RightOre (S : Subring D) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, b ≠ 0 → ∃ x ∈ S, x ≠ 0 ∧ ∃ y ∈ S, a*x = b*y

def Right (S : Subring D) (x : D) : Prop :=
  ∃ b ∈ S, b ≠ 0 ∧ x*b ∈ S

theorem Right.of_mem (hx : x ∈ S) : Right S x :=
  ⟨1,S.one_mem,one_ne_zero,by rwa [mul_one]⟩

theorem RightOre.common (h : RightOre S) {a b : D} (ha : a ∈ S) (ha' : a ≠ 0)
    (hb : b ∈ S) (hb' : b ≠ 0) :
    ∃ c ∈ S, c ≠ 0 ∧ (∃ u ∈ S, c = a*u) ∧ ∃ v ∈ S, c = b*v := by
  obtain ⟨u,hu,hu',v,hv,he⟩ := h a ha b hb hb'
  exact ⟨a*u,S.mul_mem ha hu,mul_ne_zero ha' hu',⟨u,hu,rfl⟩,v,hv,he⟩

theorem RightOre.pair (h : RightOre S) (hx : Right S x) (hy : Right S y) :
    ∃ b ∈ S, b ≠ 0 ∧ x*b ∈ S ∧ y*b ∈ S := by
  obtain ⟨a,ha,ha',hax⟩ := hx
  obtain ⟨b,hb,hb',hby⟩ := hy
  obtain ⟨c,hc,hc',⟨u,hu,heu⟩,v,hv,hev⟩ := h.common ha ha' hb hb'
  exact ⟨c,hc,hc',by rw [heu,← mul_assoc];exact S.mul_mem hax hu,
    by rw [hev,← mul_assoc];exact S.mul_mem hby hv⟩

theorem Right.add (h : RightOre S) (hx : Right S x) (hy : Right S y) : Right S (x+y) := by
  obtain ⟨b,hb,hb',hu,hv⟩ := h.pair hx hy
  exact ⟨b,hb,hb',by rw [add_mul];exact S.add_mem hu hv⟩

theorem Right.neg (hx : Right S x) : Right S (-x) := by
  obtain ⟨b,hb,hb',hu⟩ := hx
  exact ⟨b,hb,hb',by rw [neg_mul];exact S.neg_mem hu⟩

theorem Right.inv (hx : Right S x) : Right S x⁻¹ := by
  by_cases hn : x = 0
  · rw [hn,inv_zero]; exact .of_mem S.zero_mem
  obtain ⟨b,hb,hb',hu⟩ := hx
  exact ⟨x*b,hu,mul_ne_zero hn hb',by rwa [inv_mul_cancel_left₀ hn]⟩

theorem Right.mul (h : RightOre S) (hx : Right S x) (hy : Right S y) : Right S (x*y) := by
  obtain ⟨a,ha,ha',hax⟩ := hy
  obtain ⟨b,hb,hb',hby⟩ := hx
  obtain ⟨u,hu,hu',v,hv,he⟩ := h _ hax _ hb hb'
  refine ⟨a*u,S.mul_mem ha hu,mul_ne_zero ha' hu',?_⟩
  rw [mul_assoc,← mul_assoc y a u,he,← mul_assoc]
  exact S.mul_mem hby hv

theorem RightOre.clear (h : RightOre S) (hx : x ∈ Subfield.closure (S : Set D)) :
    Right S x := by
  induction hx using Subfield.closure_induction with
  | mem x hx => exact .of_mem hx
  | one => exact .of_mem S.one_mem
  | add _ _ _ _ h₁ h₂ => exact .add h h₁ h₂
  | neg _ _ h₁ => exact .neg h₁
  | inv _ _ h₁ => exact .inv h₁
  | mul _ _ _ _ h₁ h₂ => exact .mul h h₁ h₂

theorem RightOre.clear_finset (h : RightOre S) (A : Finset D)
    (ha : ∀ x ∈ A, Right S x) : ∃ b ∈ S, b ≠ 0 ∧ ∀ x ∈ A, x*b ∈ S := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1,S.one_mem,one_ne_zero,by simp⟩
  | @insert x A _ ih =>
    obtain ⟨a,ha₁,ha₂,hax⟩ := ha x (Finset.mem_insert_self _ _)
    obtain ⟨b,hb,hb',hby⟩ := ih (fun y hy => ha y (Finset.mem_insert_of_mem hy))
    obtain ⟨c,hc,hc',⟨u,hu,heu⟩,v,hv,hev⟩ := h.common ha₁ ha₂ hb hb'
    refine ⟨c,hc,hc',fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [heu,← mul_assoc];exact S.mul_mem hax hu
    rw [hev,← mul_assoc];exact S.mul_mem (hby y hy) hv

end Parafree.Fractions
