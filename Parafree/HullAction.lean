module

public import Parafree.CosetSlices
import Lean.Elab.Tactic.Omega

/-!
# Conjugation by group elements and the division closure of a normal subgroup
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


noncomputable def conj (σ : G →* D) (g : G) : D ≃+* D :=
  { toFun := fun a => σ g * a * σ g⁻¹
    invFun := fun a => σ g⁻¹ * a * σ g
    left_inv := fun a => by
      dsimp only
      rw [← mul_assoc,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul,mul_assoc,← map_mul,
        inv_mul_cancel,map_one,mul_one]
    right_inv := fun a => by
      dsimp only
      rw [← mul_assoc,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul,mul_assoc,← map_mul,
        mul_inv_cancel,map_one,mul_one]
    map_add' := fun a b => by rw [mul_add,add_mul]
    map_mul' := fun a b => by
      have hh : σ g⁻¹ * σ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
      simp only [mul_assoc,← mul_assoc (σ g⁻¹) (σ g),hh,one_mul] }

@[simp] theorem conj_act (g h : G) :
    conj σ g (σ h) = σ (g*h*g⁻¹) := by
  change σ g * σ h * σ g⁻¹ = _
  rw [← map_mul,← map_mul]

theorem conj_mem [H.Normal] (g : G) (hx : x ∈ hull σ H) :
    conj σ g x ∈ hull σ H := by
  unfold hull at hx
  induction hx using Subfield.closure_induction with
  | mem _ h =>
    obtain ⟨a,ha,rfl⟩ := h
    rw [conj_act]
    exact in_hull (Subgroup.Normal.conj_mem inferInstance a ha g)
  | one => rw [map_one];exact one_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | neg _ _ h => rw [map_neg];exact neg_mem h
  | inv _ _ h => rw [map_inv₀];exact inv_mem h
  | mul _ _ _ _ h₁ h₂ => rw [map_mul];exact mul_mem h₁ h₂

theorem move_across (σ : G →* D) (g : G) (x : D) : σ g * x = conj σ g x * σ g := by
  change _ = σ g * x * σ g⁻¹ * σ g
  rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

theorem move_back (σ : G →* D) (g : G) (x : D) : x * σ g = σ g * conj σ g⁻¹ x := by
  change _ = σ g * (σ g⁻¹ * x * σ (g⁻¹)⁻¹)
  rw [inv_inv,← mul_assoc,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]

end Parafree.Fractions
