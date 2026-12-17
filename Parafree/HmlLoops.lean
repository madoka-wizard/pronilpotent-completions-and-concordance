module

public import Parafree.HmlPrism
import Lean.Elab.Tactic.Omega

/-!
# The projection of coset-labelled bar chains to the subgroup
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cosets

open Finsupp groupHomology Wreath
open scoped MonoidAlgebra

variable {G : Type} [Group G] {U : Subgroup G} [U.Normal] (s : Transversal U)

abbrev projQ (U : Subgroup G) [U.Normal] := QuotientGroup.mk' U

theorem dest_sub (u : U) (q : G ⧸ U) : dest (projQ U) u.val q = q := by
  have hu : projQ U u.val = 1 := (QuotientGroup.eq_one_iff _).mpr u.property
  rw [dest,hu,inv_one,one_mul]

variable (R : Type) [CommRing R]

def project₁ : (G →₀ R[G ⧸ U]) →ₗ[R] (U →₀ R) :=
  derive fun g q => single (s.loop g q) 1

def project₂ : (G × G →₀ R[G ⧸ U]) →ₗ[R] (U × U →₀ R) :=
  derive fun a q => single (s.loop a.1 q,s.loop a.2 (dest (projQ U) a.1 q)) 1

def project₃ : (G × G × G →₀ R[G ⧸ U]) →ₗ[R] (U × U × U →₀ R) :=
  derive fun a q => single (s.loop a.1 q,s.loop a.2.1 (dest (projQ U) a.1 q),
    s.loop a.2.2 (dest (projQ U) (a.1*a.2.1) q)) 1

variable {R}

theorem project₁_atom (g : G) (q : G ⧸ U) (r : R) :
    project₁ s R (atom g q r) = single (s.loop g q) r := by
  rw [project₁,derive_atom,smul_single,smul_eq_mul,mul_one]

theorem project₂_atom (g h : G) (q : G ⧸ U) (r : R) :
    project₂ s R (atom (g,h) q r) = single (s.loop g q,s.loop h (dest (projQ U) g q)) r := by
  rw [project₂,derive_atom,smul_single,smul_eq_mul,mul_one]

theorem project₃_atom (g h k : G) (q : G ⧸ U) (r : R) :
    project₃ s R (atom (g,h,k) q r) = single
      (s.loop g q,s.loop h (dest (projQ U) g q),s.loop k (dest (projQ U) (g*h) q)) r := by
  rw [project₃,derive_atom,smul_single,smul_eq_mul,mul_one]

theorem project_d₂ (x : G × G →₀ R[G ⧸ U]) :
    d₂₁ (Surface.trivial R U) (project₂ s R x) = project₁ s R (d₂₁ (space R (projQ U)) x) := by
  induction x using Cosets.induction with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | point a q r =>
    obtain ⟨g,h⟩ := a
    rw [project₂_atom,d₂₁_single,d₂_atom,map_add,map_sub,project₁_atom,project₁_atom,
      project₁_atom,s.loop_mul]
    rfl

theorem project_d₃ (x : G × G × G →₀ R[G ⧸ U]) :
    d₃₂ (Surface.trivial R U) (project₃ s R x) = project₂ s R (d₃₂ (space R (projQ U)) x) := by
  induction x using Cosets.induction with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | point a q r =>
    obtain ⟨g,h,k⟩ := a
    rw [project₃_atom,d₃₂_single,d₃_atom,map_sub,map_add,map_sub,project₂_atom,project₂_atom,
      project₂_atom,project₂_atom,s.loop_mul,s.loop_mul,dest_mul]
    rfl

def projected (x : cycles₂ (space R (projQ U))) : cycles₂ (Surface.trivial R U) :=
  ⟨project₂ s R x.val,by
    change d₂₁ (Surface.trivial R U) (project₂ s R x.val) = 0
    rw [project_d₂,show d₂₁ (space R (projQ U)) x.val = 0 from x.property,map_zero]⟩

theorem projects_boundary {x : G × G →₀ R[G ⧸ U]} (hx : x ∈ boundaries₂ (space R (projQ U))) :
    project₂ s R x ∈ boundaries₂ (Surface.trivial R U) := by
  obtain ⟨w,rfl⟩ := hx
  exact ⟨project₃ s R w,project_d₃ s w⟩

end Parafree.Pro.Homology.Cosets
