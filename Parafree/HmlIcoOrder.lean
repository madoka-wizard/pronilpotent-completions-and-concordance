module

public import Parafree.HmlIcoAction
public import Mathlib.SetTheory.Cardinal.Finite
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Exhaustion and uniqueness of the 120 normal forms
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Ico

def decode (s : State) : A := y^s.2.val * w s.1

theorem nine : y^(-1 : ℤ) = y^(9 : ℕ) := by
  apply mul_right_cancel (b := y)
  rw [zpow_neg_one,inv_mul_cancel,← pow_succ,y_ten]

theorem right_x (i : Fin 12) : w i * x = y^(fx i).2.val * w (fx i).1 := by
  fin_cases i
  · exact r0x
  · exact r1x
  · exact r2x
  · exact r3x
  · exact r4x
  · exact r5x
  · exact r6x
  · exact r7x
  · exact r8x
  · exact r9x
  · exact r10x
  · exact r11x

theorem right_y (i : Fin 12) : w i * y = y^(fy i).2.val * w (fy i).1 := by
  fin_cases i
  · exact r0y
  · have h := r1y
    rw [nine] at h
    exact h
  · exact r2y
  · exact r3y
  · exact r4y
  · exact r5y
  · exact r6y
  · exact r7y
  · exact r8y
  · exact r9y
  · exact r10y
  · have h := r11y
    rw [nine] at h
    exact h

theorem right (t : Fin 12 → State) (g : A)
    (h : ∀ i, w i * g = y^(t i).2.val * w (t i).1)
    (s : State) : decode (step t s) = decode s * g := by
  have hp (m : ℕ) : y^(m % 10) = y^m := by
    conv_lhs => rw [← pow_mod_orderOf]
    rw [Nat.mod_mod_of_dvd _ (orderOf_dvd_of_pow_eq_one y_ten),pow_mod_orderOf]
  change y^((s.2.val + (t s.1).2.val) % 10) * w (t s.1).1 = y^s.2.val * w s.1 * g
  rw [hp,pow_add,mul_assoc,mul_assoc,h]

abbrev origin : State := (0,0)

theorem decode_move (a : A) (s : State) : decode (move a s) = decode s * a := by
  let L : Subgroup A :=
    { carrier := {u | ∀ t, decode (move u t) = decode t * u}
      one_mem' := fun t => by rw [move_one,mul_one]
      mul_mem' := by
        intro u v hu hv t
        rw [move_mul,hv,hu,mul_assoc]
      inv_mem' := by
        intro u hu t
        have h := hu (move u⁻¹ t)
        rw [← move_mul,inv_mul_cancel,move_one] at h
        rw [h,mul_inv_cancel_right] }
  have he : L = ⊤ := generate L
    (fun s => by rw [move_x]; exact right fx x right_x s)
    (fun s => by rw [move_y]; exact right fy y right_y s)
  have ha : a ∈ L := he.ge (Subgroup.mem_top _)
  exact ha s

def code (a : A) : State := move a origin

theorem decode_code (a : A) : decode (code a) = a := by
  rw [code,decode_move]
  have h : decode origin = 1 := by change y^0 * 1 = 1; simp
  rw [h,one_mul]

theorem code_injective : Function.Injective code :=
  Function.LeftInverse.injective decode_code

end Parafree.Pro.Homology.Revised.Ico

end

/-!
## Order 120 with explicit inverse functions
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Ico

theorem power_y (k : ℕ) : move (y^k) origin = (0,Fin.ofNat 10 k) := by
  induction k with
  | zero => rw [pow_zero,move_one];rfl
  | succ k ih =>
    rw [pow_succ,move_mul,ih,move_y]
    exact Prod.ext rfl (Fin.ofNat_add k 1)

theorem at_x (i : Fin 12) (k : Fin 10) :
    X (i,k) = ((fx i).1,k+(fx i).2) := rfl
theorem at_y (i : Fin 12) (k : Fin 10) :
    Y (i,k) = ((fy i).1,k+(fy i).2) := rfl

set_option maxHeartbeats 1300000 in
theorem transversal (i : Fin 12) (k : Fin 10) : move (w i) (0,k) = (i,k) := by
  fin_cases i <;>
    simp [w,move_mul,move_one,move_x,move_y,at_x,at_y,fx,fy]

theorem code_decode (s : State) : code (decode s) = s := by
  rw [code,decode,move_mul,power_y,transversal]
  exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt s.2.isLt))

def equiv : A ≃ State := ⟨code,decode,decode_code,code_decode⟩

instance finite : Finite A := Finite.of_equiv State equiv.symm

theorem order : Nat.card A = 120 := by
  rw [Nat.card_congr equiv,Nat.card_prod,Nat.card_fin,Nat.card_fin]

theorem x_nontrivial : x ≠ 1 := by
  intro h
  have he := congrArg code h
  rw [code,code,move_x,move_one] at he
  exact (by decide : X origin ≠ origin) he

theorem y_order : orderOf y = 10 := by
  apply Nat.le_antisymm (orderOf_le_of_pow_eq_one (by decide) y_ten)
  by_contra! h
  have hm := power_y (orderOf y)
  rw [pow_orderOf_eq_one,move_one] at hm
  have hc : (Fin.ofNat 10 (orderOf y)).val = 0 := congrArg (fun s : State => s.2.val) hm.symm
  have ht := orderOf_pos y
  rw [Fin.val_ofNat,Nat.mod_eq_of_lt h] at hc
  omega

end Parafree.Pro.Homology.Revised.Ico

end

/-!
## Two generating pairs of orders three and five
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Ico

set_option maxRecDepth 8000
set_option maxHeartbeats 3200000

def a3 : A := x * x * x * x * x * y * x * x * y * y * y
def b3 : A := x * x * x * y * x * x * y * y * x * x

theorem a3_pow : a3 ^ 3 = 1 := by
  apply code_injective
  simp only [code,a3,pow_succ,pow_zero,move_mul,move_one,move_x,move_y]
  rfl

theorem b3_pow : b3 ^ 3 = 1 := by
  apply code_injective
  simp only [code,b3,pow_succ,pow_zero,move_mul,move_one,move_x,move_y]
  rfl

theorem a3_ne : a3 ≠ 1 := by
  intro h
  have he := congrArg code h
  simp only [code,a3,move_mul,move_one,move_x,move_y] at he
  revert he
  decide

theorem b3_ne : b3 ≠ 1 := by
  intro h
  have he := congrArg code h
  simp only [code,b3,move_mul,move_one,move_x,move_y] at he
  revert he
  decide

theorem x3 : a3 * b3 * a3 * a3 * b3 * b3 = x := by
  apply code_injective
  simp only [code,a3,b3,move_mul,move_x,move_y]
  rfl

theorem y3 : a3 * b3 = y := by
  apply code_injective
  simp only [code,a3,b3,move_mul,move_x,move_y]
  rfl

theorem top3 (H : Subgroup A) (ha : a3 ∈ H) (hb : b3 ∈ H) : H = ⊤ := by
  apply generate
  · rw [← x3]
    exact (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem ha hb) ha) ha) hb) hb)
  rw [← y3]
  exact (H.mul_mem ha hb)

def a5 : A := x * x * x * y
def b5 : A := x * x * y * y * y * x

theorem a5_pow : a5 ^ 5 = 1 := by
  apply code_injective
  simp only [code,a5,pow_succ,pow_zero,move_mul,move_one,move_x,move_y]
  rfl

theorem b5_pow : b5 ^ 5 = 1 := by
  apply code_injective
  simp only [code,b5,pow_succ,pow_zero,move_mul,move_one,move_x,move_y]
  rfl

theorem a5_ne : a5 ≠ 1 := by
  intro h
  have he := congrArg code h
  simp only [code,a5,move_mul,move_one,move_x,move_y] at he
  revert he
  decide

theorem b5_ne : b5 ≠ 1 := by
  intro h
  have he := congrArg code h
  simp only [code,b5,move_mul,move_one,move_x,move_y] at he
  revert he
  decide

theorem x5 : b5 * b5 * a5 = x := by
  apply code_injective
  simp only [code,a5,b5,move_mul,move_x,move_y]
  rfl

theorem y5 : b5 * a5 * a5 * a5 * a5 * b5 = y := by
  apply code_injective
  simp only [code,a5,b5,move_mul,move_x,move_y]
  rfl

theorem top5 (H : Subgroup A) (ha : a5 ∈ H) (hb : b5 ∈ H) : H = ⊤ := by
  apply generate
  · rw [← x5]
    exact (H.mul_mem (H.mul_mem hb hb) ha)
  rw [← y5]
  exact (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hb ha) ha) ha) ha) hb)

end Parafree.Pro.Homology.Revised.Ico

end
