module

public import Parafree.PolyOre
import Lean.Elab.Tactic.Omega

/-!
# An abelian layer and coefficient rings stable under conjugation
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


variable {J : Subgroup G} {Γ : Type w} [AddCommGroup Γ]

/-- The degree function is defined on the ambient group. Its values outside J
are never used. The order will be chosen separately. -/
structure Layer (H J : Subgroup G) (Γ : Type w) [AddCommGroup Γ] where
  le : H ≤ J
  deg : G → Γ
  prod : ∀ a ∈ J, ∀ b ∈ J, deg (a*b) = deg a + deg b
  ker : ∀ a ∈ J, deg a = 0 ↔ a ∈ H

namespace Layer

variable (L : Layer H J Γ)

@[simp] theorem one : L.deg 1 = 0 := (L.ker _ J.one_mem).mpr H.one_mem

theorem inv {g : G} (hg : g ∈ J) : L.deg g⁻¹ = -L.deg g := by
  have he := L.prod _ (J.inv_mem hg) _ hg
  rw [inv_mul_cancel,L.one] at he
  exact eq_neg_of_add_eq_zero_left he.symm

theorem eq {g t : G} (hg : g ∈ J) (ht : t ∈ J) :
    L.deg g = L.deg t ↔ g*t⁻¹ ∈ H := by
  rw [← L.ker _ (J.mul_mem hg (J.inv_mem ht)),L.prod _ hg _ (J.inv_mem ht),
    L.inv ht,← sub_eq_add_neg,sub_eq_zero]

end Layer

structure Coeff (σ : G →* D) (H : Subgroup G) where
  ring : Subring D
  group : ∀ {g}, g ∈ H → σ g ∈ ring
  stable : ∀ (g : G), ∀ {x : D}, x ∈ ring → conj σ g x ∈ ring
  le : ring ≤ (hull σ H).toSubring

namespace Coeff

def full (σ : G →* D) (H : Subgroup G) [H.Normal] : Coeff σ H :=
  ⟨(hull σ H).toSubring,fun h => in_hull h,fun g _ h => conj_mem g h,le_rfl⟩

theorem step (A : Coeff σ H) (g t : G) (h : g*t⁻¹ ∈ H) (hx : x*σ g⁻¹ ∈ A.ring) :
    x*σ t⁻¹ ∈ A.ring := by
  have he := A.ring.mul_mem hx (A.group h)
  rwa [mul_assoc,← map_mul,inv_mul_cancel_left] at he

theorem conj_iter (σ : G →* D) (g t : G) (x : D) :
    conj σ g (conj σ t x) = conj σ (g*t) x := by
  change σ g * (σ t * x * σ t⁻¹) * σ g⁻¹ = σ (g*t)*x*σ (g*t)⁻¹
  rw [mul_inv_rev,map_mul,map_mul]
  simp only [mul_assoc]

theorem conj_unit (σ : G →* D) (x : D) : conj σ 1 x = x := by
  change σ 1 * x * σ (1:G)⁻¹ = x
  rw [inv_one,map_one,one_mul,mul_one]

end Coeff

end Parafree.Fractions
