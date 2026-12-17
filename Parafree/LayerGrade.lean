module

public import Parafree.Layer
public import Parafree.HahnGrading
import Lean.Elab.Tactic.Omega

/-!
# Homogeneous coefficients including the coset representative
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


variable {J : Subgroup G} {Γ : Type w} [AddCommGroup Γ]

namespace Layer

variable (L : Layer H J Γ) (A : Coeff σ H) {n m : Γ}

def Hom (n : Γ) (x : D) : Prop :=
  x = 0 ∨ ∃ g ∈ J, L.deg g = n ∧ x*σ g⁻¹ ∈ A.ring

theorem special {g : G} (hg : g ∈ J) (hx : x ∈ A.ring) :
    L.Hom A (L.deg g) (x*σ g) :=
  .inr ⟨g,hg,rfl,by rw [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one];exact hx⟩

variable {L A}

theorem Hom.norm {g : G} (hx : L.Hom A (L.deg g) x) (hg : g ∈ J) :
    x*σ g⁻¹ ∈ A.ring := by
  rcases hx with rfl | ⟨t,ht,he,hx⟩
  · rw [zero_mul];exact A.ring.zero_mem
  exact A.step _ _ ((L.eq ht hg).mp he) hx

theorem Hom.at_zero (hx : L.Hom A 0 x) : x ∈ A.ring := by
  have hh : L.Hom A (L.deg 1) x := by rwa [L.one]
  simpa only [inv_one,map_one,mul_one] using hh.norm J.one_mem

theorem Hom.add (hx : L.Hom A n x) (hy : L.Hom A n y) :
    L.Hom A n (x+y) := by
  rcases hx with rfl | ⟨g,hg,rfl,hx⟩
  · rwa [zero_add]
  exact .inr ⟨g,hg,rfl,by rw [add_mul]; exact A.ring.add_mem hx (hy.norm hg)⟩

theorem Hom.neg (hx : L.Hom A n x) : L.Hom A n (-x) := by
  rcases hx with rfl | ⟨g,hg,rfl,hx⟩
  · exact .inl neg_zero
  exact .inr ⟨g,hg,rfl,by rw [neg_mul]; exact A.ring.neg_mem hx⟩

theorem Hom.mul (hx : L.Hom A n x) (hy : L.Hom A m y) :
    L.Hom A (n+m) (x*y) := by
  rcases hx with rfl | ⟨g,hg,rfl,hx⟩
  · exact .inl (zero_mul _)
  rcases hy with rfl | ⟨t,ht,rfl,hy⟩
  · exact .inl (mul_zero _)
  refine .inr ⟨g*t,J.mul_mem hg ht,L.prod _ hg _ ht,?_⟩
  have he := A.ring.mul_mem hx (A.stable g hy)
  change x * σ g⁻¹ * (σ g * (y * σ t⁻¹) * σ g⁻¹) ∈ A.ring at he
  rw [← mul_assoc,← mul_assoc,mul_assoc x,← map_mul,inv_mul_cancel,map_one,mul_one] at he
  rw [mul_inv_rev,map_mul]
  simpa only [mul_assoc] using he

theorem Hom.inv {g : G} (hg : g ∈ J) (hu : (x*σ g⁻¹)⁻¹ ∈ A.ring) :
    L.Hom A (-L.deg g) x⁻¹ := by
  refine .inr ⟨g⁻¹,J.inv_mem hg,L.inv hg,?_⟩
  have he := A.stable g⁻¹ hu
  change σ g⁻¹ * (x*σ g⁻¹)⁻¹ * σ (g⁻¹)⁻¹ ∈ A.ring at he
  rwa [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (act_ne_zero σ _),one_mul] at he

theorem Hom.full_inv [H.Normal] (hx : L.Hom (Coeff.full σ H) n x) :
    L.Hom (Coeff.full σ H) (-n) x⁻¹ := by
  rcases hx with rfl | ⟨g,hg,rfl,hx⟩
  · exact .inl inv_zero
  exact Hom.inv hg ((hull σ H).inv_mem hx)

def grade (L : Layer H J Γ) (A : Coeff σ H) : Skew.Grade Γ D where
  part n :=
    { carrier := {x | L.Hom A n x}
      zero_mem' := Or.inl rfl
      add_mem' := Hom.add
      neg_mem' := Hom.neg }
  one := Or.inr ⟨1,J.one_mem,L.one,by rw [inv_one,map_one,one_mul];exact A.ring.one_mem⟩
  mul := Hom.mul

end Layer

end Parafree.Fractions
