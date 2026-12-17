module

public import Parafree.FaithfulGraph
import Lean.Elab.Tactic.Omega

/-!
# Hahn expansion of the division closure of a group
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


variable {J : Subgroup G} {Γ : Type w} [AddCommGroup Γ]

open HahnSeries

attribute [local instance] Skew.division

variable [H.Normal] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

structure Axis (σ : G →* D) (H J : Subgroup G) [H.Normal] (Γ : Type w)
    [AddCommGroup Γ] extends Layer H J Γ where
  independent : Independent σ H
  growth : VirtAb (G ⧸ H)

namespace Axis

variable (A : Axis σ H J Γ)

noncomputable def graph := A.toLayer.bridge A.independent A.growth

open scoped Classical in
noncomputable def exp (x : D) : D⟦Γ⟧ :=
  if h : x ∈ hull σ J then Classical.choose (A.graph.total (poly_closure h)) else 0

theorem rel (hx : x ∈ hull σ J) : A.graph.Rel x (A.exp x) := by
  rw [exp,dif_pos hx]
  exact Classical.choose_spec _

theorem zero_iff (hx : x ∈ hull σ J) : A.exp x = 0 ↔ x = 0 :=
  (A.rel hx).zero_iff.symm

@[simp] theorem zero : A.exp 0 = 0 := (A.zero_iff (zero_mem _)).mpr rfl

theorem add (hx : x ∈ hull σ J) (hy : y ∈ hull σ J) :
    A.exp (x+y) = A.exp x + A.exp y :=
  (A.rel (add_mem hx hy)).unique ((A.rel hx).add (A.rel hy))

theorem neg (hx : x ∈ hull σ J) : A.exp (-x) = -A.exp x :=
  (A.rel (neg_mem hx)).unique (A.rel hx).neg

theorem mul (hx : x ∈ hull σ J) (hy : y ∈ hull σ J) :
    A.exp (x*y) = A.exp x * A.exp y :=
  (A.rel (mul_mem hx hy)).unique ((A.rel hx).mul (A.rel hy))

theorem inverse (hx : x ∈ hull σ J) : A.exp x⁻¹ = (A.exp x)⁻¹ :=
  (A.rel (inv_mem hx)).unique (A.rel hx).inv

theorem term {g : G} (hg : g ∈ J) (hx : x ∈ hull σ H) :
    A.exp (x*σ g) = single (A.deg g) (x*σ g) :=
  (A.rel (mul_mem (hull_mono A.le hx) (in_hull hg))).unique
    (Bridge.extend (Layer.Base.term hg hx))

theorem act {g : G} (hg : g ∈ J) : A.exp (σ g) = single (A.deg g) (σ g) := by
  simpa only [one_mul] using A.term hg (show (1:D) ∈ hull σ H from one_mem _)

theorem scalar (hx : x ∈ hull σ H) : A.exp x = single 0 x := by
  simpa only [map_one,mul_one,Layer.one] using A.term J.one_mem hx

theorem good (hx : x ∈ hull σ J) :
    (A.toLayer.grade (Coeff.full σ H)).Good (A.exp x) := by
  obtain ⟨a,X,hX,ha,hY⟩ := A.rel hx
  have hn := mt (A.graph.eq_zero hX).mpr ha
  have h₁ : A.toLayer.Base σ a X := hX
  have h₂ : A.toLayer.Base σ (a*x) (X*A.exp x) := hY
  have hc : A.toLayer.Hom (Coeff.full σ H) X.order X.leadingCoeff := by
    rw [leadingCoeff_eq]; exact h₁.good _
  have hu : (A.toLayer.grade (Coeff.full σ H)).Good X⁻¹ := h₁.good.inverse hn hc.full_inv
  simpa only [inv_mul_cancel_left₀ hn] using hu.mul h₂.good

end Axis

end Parafree.Fractions
