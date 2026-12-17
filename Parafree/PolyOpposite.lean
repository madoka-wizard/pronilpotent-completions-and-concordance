module

public import Parafree.PolyOre
public import Parafree.RightFractions
public import Mathlib.Algebra.Field.Opposite
import Lean.Elab.Tactic.Omega

/-!
# Right denominators via the opposite division ring
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


open MulOpposite

noncomputable def reverseAct (σ : G →* D) : G →* Dᵐᵒᵖ where
  toFun g := op (σ g⁻¹)
  map_one' := by simp
  map_mul' x y := by simp only [mul_inv_rev,map_mul,op_mul]

theorem hull_op (hx : x ∈ hull σ H) : op x ∈ hull (reverseAct σ) H := by
  unfold hull at hx
  induction hx using Subfield.closure_induction with
  | mem _ h =>
    obtain ⟨g,hg,rfl⟩ := h
    have he : op (σ g) = reverseAct σ g⁻¹ := by simp [reverseAct]
    rw [he]
    exact in_hull (H.inv_mem hg)
  | one => rw [op_one];exact one_mem _
  | add _ _ _ _ h₁ h₂ => rw [op_add];exact add_mem h₁ h₂
  | neg _ _ h => rw [op_neg];exact neg_mem h
  | inv _ _ h => rw [op_inv];exact inv_mem h
  | mul _ _ _ _ h₁ h₂ => rw [op_mul];exact mul_mem h₂ h₁

theorem hull_unop {a : Dᵐᵒᵖ} (ha : a ∈ hull (reverseAct σ) H) :
    unop a ∈ hull σ H := by
  unfold hull at ha
  induction ha using Subfield.closure_induction with
  | mem _ h =>
    obtain ⟨g,hg,rfl⟩ := h
    exact in_hull (H.inv_mem hg)
  | one => rw [unop_one];exact one_mem _
  | add _ _ _ _ h₁ h₂ => rw [unop_add];exact add_mem h₁ h₂
  | neg _ _ h => rw [unop_neg];exact neg_mem h
  | inv _ _ h => rw [unop_inv];exact inv_mem h
  | mul _ _ _ _ h₁ h₂ => rw [unop_mul];exact mul_mem h₂ h₁

variable [H.Normal] {J : Subgroup G}

theorem Independent.opposite (hi : Independent σ H) : Independent (reverseAct σ) H := by
  intro a ha ho
  apply unop_injective
  rw [unop_zero]
  apply hi _ (hull_unop ha)
  clear ha
  induction ho with
  | zero => rw [unop_zero];exact .zero
  | @term x g hx hg =>
    change Outside σ H (σ g⁻¹ * unop x)
    rw [move_across]
    exact .term (conj_mem _ (hull_unop hx)) (mt H.inv_mem_iff.mp hg)
  | add _ _ h₁ h₂ => rw [unop_add];exact .add h₁ h₂

theorem Poly.opposite (hx : Poly σ H J x) : Poly (reverseAct σ) H J (op x) := by
  induction hx with
  | zero => rw [op_zero];exact .zero
  | @single g a hg ha =>
    have he : op (σ g) = reverseAct σ g⁻¹ := by simp [reverseAct]
    rw [op_mul,he,move_across]
    exact .single (J.inv_mem hg) (conj_mem _ (hull_op ha))
  | add _ _ h₁ h₂ => rw [op_add];exact .add h₁ h₂

theorem Poly.of_opposite {a : Dᵐᵒᵖ} (ha : Poly (reverseAct σ) H J a) :
    Poly σ H J (unop a) := by
  induction ha with
  | zero => rw [unop_zero];exact .zero
  | @single g x hg hx =>
    change Poly σ H J (σ g⁻¹ * unop x)
    rw [move_across]
    exact .single (J.inv_mem hg) (conj_mem _ (hull_unop hx))
  | add _ _ h₁ h₂ => rw [unop_add];exact .add h₁ h₂

theorem poly_right_ore (J : Subgroup G) (hi : Independent σ H) (hv : VirtAb (G ⧸ H)) :
    RightOre (polynomials σ H J) := by
  intro a ha b hb hn
  obtain ⟨x,hx,hx',y,hy,he⟩ := poly_ore J hi.opposite hv _ (Poly.opposite ha)
    _ (Poly.opposite hb) ((op_ne_zero_iff b).mpr hn)
  exact ⟨unop x,Poly.of_opposite hx,(unop_ne_zero_iff x).mpr hx',unop y,
    Poly.of_opposite hy,congrArg unop he⟩

end Parafree.Fractions
