module

public import Parafree.HmlPaths
import Lean.Elab.Tactic.Omega

/-!
# The chain homotopy for a change of coset representatives in degree two
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cosets

open Finsupp groupHomology
open scoped MonoidAlgebra

variable {G Q : Type} [Group G] [Group Q] (π : G →* Q) (t : Q → G)

def walk (g : G) (q : Q) : G := (t q)⁻¹ * g * t (dest π g q)

theorem walk_mul (g h : G) (q : Q) :
    walk π t (g*h) q = walk π t g q * walk π t h (dest π g q) := by
  simp only [walk,dest_mul,mul_assoc,mul_inv_cancel_left]

theorem square (g : G) (q : Q) : t q * walk π t g q = g * t (dest π g q) := by
  simp only [walk,mul_assoc,mul_inv_cancel_left]

variable (R : Type) [CommRing R]

def move : (G × G →₀ R[Q]) →ₗ[R] (G × G →₀ R[Q]) :=
  derive fun a q => atom (walk π t a.1 q,walk π t a.2 (dest π a.1 q)) (dest π (t q) q) 1

def prism₁ : (G →₀ R[Q]) →ₗ[R] (G × G →₀ R[Q]) :=
  derive fun g q => atom (t q,walk π t g q) q 1 - atom (g,t (dest π g q)) q 1

def prism₂ : (G × G →₀ R[Q]) →ₗ[R] (G × G × G →₀ R[Q]) :=
  derive fun a q =>
    atom (t q,walk π t a.1 q,walk π t a.2 (dest π a.1 q)) q 1 -
    atom (a.1,t (dest π a.1 q),walk π t a.2 (dest π a.1 q)) q 1 +
    atom (a.1,a.2,t (dest π (a.1*a.2) q)) q 1

variable {R}

theorem move_atom (g h : G) (q : Q) (r : R) :
    move π t R (atom (g,h) q r) =
      atom (walk π t g q,walk π t h (dest π g q)) (dest π (t q) q) r := by
  rw [move,derive_atom,smul_atom]

theorem prism (x : G × G →₀ R[Q]) :
    d₃₂ (space R π) (prism₂ π t R x) + prism₁ π t R (d₂₁ (space R π) x) =
      move π t R x - x := by
  induction x using Cosets.induction with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm,hx,hy]
    abel
  | point a q r =>
    obtain ⟨g,h⟩ := a
    rw [move_atom,d₂_atom]
    simp only [prism₁,prism₂,derive_atom,map_add,map_sub,smul_add,smul_sub,smul_atom]
    rw [d₃_atom,d₃_atom,d₃_atom]
    simp only [walk_mul,square,dest_mul]
    abel

theorem prism_cycle (x : cycles₂ (space R π)) :
    move π t R x.val - x.val ∈ boundaries₂ (space R π) := by
  refine ⟨prism₂ π t R x.val,?_⟩
  have he := prism π t x.val
  rw [show d₂₁ (space R π) x.val = 0 from x.property,map_zero,add_zero] at he
  exact he

end Parafree.Pro.Homology.Cosets
