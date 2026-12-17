module

public import Parafree.HmlShift
import Lean.Elab.Tactic.Omega

/-!
# Affine coordinates respect the lower central filtration
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Lamp

open scoped commutatorElement

structure Chart (k G : Type) [Field k] [Group G] where
  ht : G → ℤ
  tr : G → Seq k
  degree (x y : G) : ht (x * y) = ht x + ht y
  product (x y : G) : tr (x * y) = tr x + ((shift k) ^ ht x) (tr y)

namespace Chart

variable {k G : Type} [Field k] [Group G] (C : Chart k G)

theorem ht_one : C.ht 1 = 0 := by
  have h := C.degree 1 1
  rw [one_mul] at h
  omega

theorem ht_inv (x : G) : C.ht x⁻¹ = -C.ht x := by
  have h := C.degree x x⁻¹
  rw [mul_inv_cancel,C.ht_one] at h
  omega

theorem prod_flat {x : G} (h : C.ht x = 0) (y : G) :
    C.tr (x*y) = C.tr x + C.tr y := by
  rw [C.product,h,zpow_zero]
  rfl

theorem tr_one : C.tr 1 = 0 := by
  have h := C.prod_flat C.ht_one 1
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem tr_inv {x : G} (h : C.ht x = 0) : C.tr x⁻¹ = -C.tr x := by
  have he := C.prod_flat h x⁻¹
  rw [mul_inv_cancel,C.tr_one] at he
  exact eq_neg_of_add_eq_zero_right he.symm

theorem ht_comm (x y : G) : C.ht ⁅x,y⁆ = 0 := by
  rw [commutatorElement_def,C.degree,C.degree,C.degree,C.ht_inv,C.ht_inv]
  omega

theorem tr_comm (x y : G) : C.tr ⁅x,y⁆ = C.tr (x*y) - C.tr (y*x) := by
  rw [eq_sub_iff_add_eq,← C.prod_flat (C.ht_comm x y),commutatorElement_def]
  simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]

theorem tr_comm_right (x y : G) (hy : C.ht y = 0) :
    C.tr ⁅x,y⁆ = ((shift k) ^ C.ht x) (C.tr y) - C.tr y := by
  rw [C.tr_comm,C.product,C.prod_flat hy]
  abel

def deep (n : ℕ) : Subgroup G where
  carrier := {x | C.ht x = 0 ∧ Before (C.tr x) n}
  one_mem' := ⟨C.ht_one,by rw [C.tr_one]; exact fun _ _ => rfl⟩
  mul_mem' {x y} hx hy := by
    refine ⟨by rw [C.degree,hx.1,hy.1,zero_add],fun i hi => ?_⟩
    rw [C.prod_flat hx.1,Pi.add_apply,hx.2 i hi,hy.2 i hi,add_zero]
  inv_mem' {x} hx := by
    refine ⟨by rw [C.ht_inv,hx.1,neg_zero],fun i hi => ?_⟩
    rw [C.tr_inv hx.1,Pi.neg_apply,hx.2 i hi,neg_zero]

theorem lower (n : ℕ) : lowerCentral G (n+1) ≤ C.deep (n+1) := by
  induction n with
  | zero =>
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    refine ⟨C.ht_comm _ _,fun i hi => ?_⟩
    have hu (z : ℤ) (w : Seq k) : ((shift k)^z) w 0 = w 0 :=
      initial (n := 0) (fun _ h => (Nat.not_lt_zero _ h).elim) z 0 le_rfl
    rw [show i = 0 by omega,C.tr_comm,C.product,C.product,Pi.sub_apply,Pi.add_apply,
      Pi.add_apply,hu,hu,add_comm,sub_self]
  | succ n ih =>
    change ⁅lowerCentral G (n+1), ⊤⁆ ≤ _
    rw [Subgroup.commutator_comm]
    apply Subgroup.commutator_le.mpr
    intro x _ y hy
    refine ⟨C.ht_comm _ _,fun i hi => ?_⟩
    rw [C.tr_comm_right _ _ (ih hy).1,Pi.sub_apply,initial (ih hy).2 _ _ (by omega),sub_self]

theorem congr {x y : G} {n : ℕ} (h : quot G (n+1) x = quot G (n+1) y) :
    C.ht x = C.ht y ∧ ∀ i ≤ n, C.tr x i = C.tr y i := by
  have hh := C.lower n (quot_eq_one.mp
    (show quot G (n+1) (x*y⁻¹) = 1 by rw [map_mul,map_inv,h,mul_inv_cancel]))
  have he : C.ht (x*y⁻¹) = 0 := hh.1
  refine ⟨by rw [C.degree,C.ht_inv] at he; omega,fun i hi => ?_⟩
  have hl := C.prod_flat he y
  rw [inv_mul_cancel_right] at hl
  rw [hl,Pi.add_apply,hh.2 i (by omega),zero_add]

end Chart

end Parafree.Pro.Homology.Lamp
