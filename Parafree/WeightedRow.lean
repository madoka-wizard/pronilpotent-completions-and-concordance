module

public import Parafree.RowResponse
import Lean.Elab.Tactic.Omega

/-!
# The equation for a normalized derivative written as a single row
-/

@[expose] public section

noncomputable section

namespace Parafree.Fractions

universe u v w z

variable {G : Type u} [Group G] {R : Type v} [Ring R]
  {D : Type w} [DivisionRing D] {B : Type z} [Ring B] {p : ℕ}


def weighted {A : Type*} [AddCommMonoid A] (S : Finset G) (a : G → ℕ) (d : G → A) : A :=
  ∑ g ∈ S, a g • d g

omit [Group G] in
theorem weighted_map {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] (f : F)
    (S : Finset G) (a : G → ℕ) (d : G → A) :
    f (weighted S a d) = weighted S a (fun x => f (d x)) := by
  simp only [weighted,map_sum,map_nsmul]

omit [Group G] in
theorem weighted_sub (S : Finset G) (a : G → ℕ) (d e : G → R) :
    weighted S a (fun x => d x - e x) = weighted S a d - weighted S a e := by
  simp only [weighted,smul_sub,Finset.sum_sub_distrib]

omit [Group G] in
theorem weighted_inner (S : Finset G) (a : G → ℕ) (τ : G → R) (u : R) :
    weighted S a (fun g => (τ g - 1)*u) = (weighted S a τ - ↑(∑ g ∈ S, a g))*u := by
  simp only [weighted,nsmul_eq_mul,Nat.cast_sum]
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  exact Finset.sum_congr rfl fun g _ => by rw [← mul_assoc,mul_sub,mul_one]

def weightedRow (S : Finset G) (a : G → ℕ) (z : G) (c P T : R) : G →₀ R :=
  (c*P) • weighted S a (fun g => Finsupp.single g 1) +
    ((↑(∑ g ∈ S, a g) : R)*P - c*T) • Finsupp.single z 1

omit [Group G] in
theorem response_weighted (S : Finset G) (a : G → ℕ) (z : G) (c P T : R)
    (f : R →+* B) (d : G → B) :
    response f d (weightedRow S a z c P T) =
      (f c*f P)*weighted S a d +
        ((↑(∑ g ∈ S, a g) : B)*f P - f c*f T)*d z := by
  simp only [weightedRow,map_add,response_smul,weighted_map,response_one,
    map_sub,map_mul,map_natCast]

def removeInner (τ : G →* D) (d : G → D) (z g : G) : D :=
  d g - (τ g - 1)*((τ z - 1)⁻¹*d z)

theorem Cross.remove {τ : G →* D} {d : G → D} (hd : Cross τ d) (z : G) :
    Cross τ (removeInner τ d z) := by
  intro x y
  let u := (τ z - 1)⁻¹*d z
  have he : τ (x*y) - 1 = (τ x - 1) + τ x*(τ y - 1) := by
    rw [map_mul,mul_sub,mul_one,add_comm,sub_add_sub_cancel]
  rw [removeInner,hd,he,add_mul,mul_assoc,removeInner,removeInner,mul_sub,
    add_sub_add_comm]

theorem Cross.remove_commuting {τ : G →* D} {d : G → D} (hd : Cross τ d)
    {z g : G} (hc : Commute z g) (hz : τ z - 1 ≠ 0) : removeInner τ d z g = 0 := by
  let b := removeInner τ d z
  have hb : b z = 0 := by
    unfold b
    rw [removeInner,mul_inv_cancel_left₀ hz,sub_self]
  have ht := hd.remove z
  have hh := congrArg b hc.eq
  change Cross τ b at ht
  rw [ht,ht,hb,zero_add,mul_zero,add_zero] at hh
  exact (mul_eq_zero.mp (show (τ z - 1)*b g = 0 by rw [sub_mul,one_mul,hh,sub_self])).resolve_left hz

end Parafree.Fractions
