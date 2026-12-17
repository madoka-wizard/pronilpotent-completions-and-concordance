module

public import Parafree.HullAction
public import Parafree.LinearOre
import Lean.Elab.Tactic.Omega

/-!
# Finite homogeneous sums inside the ambient division ring
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


variable {J : Subgroup G}

/-- A polynomial for the crossed product over a normal subgroup. -/
inductive Poly (σ : G →* D) (H J : Subgroup G) : D → Prop where
  | zero : Poly σ H J 0
  | single {g : G} {a : D} : g ∈ J → a ∈ hull σ H → Poly σ H J (a*σ g)
  | add {a b : D} : Poly σ H J a → Poly σ H J b → Poly σ H J (a+b)

namespace Poly

theorem scalar (hx : x ∈ hull σ H) : Poly σ H J x := by
  simpa using Poly.single J.one_mem hx

theorem act {g : G} (hg : g ∈ J) : Poly σ H J (σ g) := by
  simpa using Poly.single hg (show (1 : D) ∈ hull σ H from one_mem _)

theorem neg (hx : Poly σ H J x) : Poly σ H J (-x) := by
  induction hx with
  | zero => rw [neg_zero];exact .zero
  | single hg ha => rw [← neg_mul];exact .single hg (neg_mem ha)
  | add _ _ h₁ h₂ => rw [neg_add];exact .add h₁ h₂

theorem smul (hy : Poly σ H J y) (hx : x ∈ hull σ H) : Poly σ H J (x*y) := by
  induction hy with
  | zero => rw [mul_zero];exact .zero
  | single hg ha => rw [← mul_assoc];exact .single hg (mul_mem hx ha)
  | add _ _ h₁ h₂ => rw [mul_add];exact .add h₁ h₂

theorem left [H.Normal] (hy : Poly σ H J y) {g : G} (hg : g ∈ J) :
    Poly σ H J (σ g*y) := by
  induction hy with
  | zero => rw [mul_zero];exact .zero
  | @single t a ht ha =>
    rw [← mul_assoc,move_across σ g a,mul_assoc,← map_mul]
    exact .single (J.mul_mem hg ht) (conj_mem g ha)
  | add _ _ h₁ h₂ => rw [mul_add];exact .add h₁ h₂

theorem mul [H.Normal] (hx : Poly σ H J x) (hy : Poly σ H J y) :
    Poly σ H J (x*y) := by
  induction hx with
  | zero => rw [zero_mul];exact .zero
  | single hg ha => rw [mul_assoc];exact (hy.left hg).smul ha
  | add _ _ h₁ h₂ => rw [add_mul];exact .add h₁ h₂

theorem mono (hx : Poly σ H J x) {U : Subgroup G} (h : J ≤ U) : Poly σ H U x := by
  induction hx with
  | zero => exact .zero
  | single hg ha => exact .single (h hg) ha
  | add _ _ h₁ h₂ => exact .add h₁ h₂

theorem mem_hull (hx : Poly σ H J x) (h : H ≤ J) : x ∈ hull σ J := by
  induction hx with
  | zero => exact zero_mem _
  | single hg ha => exact mul_mem (hull_mono h ha) (in_hull hg)
  | add _ _ h₁ h₂ => exact add_mem h₁ h₂

end Poly

def polynomials (σ : G →* D) (H J : Subgroup G) [H.Normal] : Subring D where
  carrier := {x | Poly σ H J x}
  zero_mem' := Poly.zero
  one_mem' := Poly.scalar (one_mem _)
  add_mem' := Poly.add
  neg_mem' := Poly.neg
  mul_mem' := Poly.mul

theorem poly_closure [H.Normal] : hull σ J ≤ Subfield.closure (polynomials σ H J : Set D) :=
  Subfield.closure_mono (by rintro _ ⟨g,hg,rfl⟩;exact Poly.act hg)

end Parafree.Fractions
