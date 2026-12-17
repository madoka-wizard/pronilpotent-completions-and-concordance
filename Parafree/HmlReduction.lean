module

public import Parafree.HmlUniversal
public import Parafree.HmlSequence
import Lean.Elab.Tactic.Omega

/-!
# Reduction of integral homology classes modulo an arbitrary integer
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Simultaneous

open Coeff Surface groupHomology
open scoped TensorProduct

variable {A : Type} [AddCommGroup A] (m : ℕ)

abbrev residue (m : ℕ) (A : Type) [AddCommGroup A] := A ⧸ multiples A m
def modQ (a : A) : residue m A := (multiples A m).mkQ a

theorem modQ_zero (a : A) : modQ m a = 0 ↔ ∃ w, a = m • w := by
  rw [modQ,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,mem_mult]

def action (a : A) : ZMod m →+ residue m A :=
  descend (Int.castRingHom (ZMod m)).toAddMonoidHom ZMod.intCast_surjective
    (AddMonoidHom.mk' (fun n : ℤ => modQ m (n • a))
      (fun x y => by rw [add_smul]; exact map_add (multiples A m).mkQ _ _))
    (by
      intro n hn
      obtain ⟨k,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n m).mp hn
      apply (modQ_zero m _).mpr
      exact ⟨k • a,by rw [mul_smul,natCast_zsmul]⟩)

theorem action_int (a : A) (n : ℤ) : action m a n = modQ m (n • a) :=
  descend_apply _ _ _ _ _

theorem action_add (a b : A) (z : ZMod m) : action m (a+b) z = action m a z + action m b z := by
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective z
  rw [action_int,action_int,action_int,smul_add]
  exact map_add (multiples A m).mkQ _ _

section Tensor

variable [Module ℤ A]

def detect : (A ⊗[ℤ] ZMod m) →+ residue m A :=
  (TensorProduct.lift (bilinear (fun (a : A) z => action m a z) (action_add m)
    (fun a z w => map_add (action m a) z w))).toAddMonoidHom

theorem detect_one (a : A) : detect m (a ⊗ₜ[ℤ] (1 : ZMod m)) = modQ m a := by
  change action m a 1 = _
  simpa only [Int.cast_one,one_smul] using action_int m a 1

end Tensor

variable (G : Type) [Group G]

/-- On chains, replace each integer coefficient by its class modulo m. -/
def reduce : second ℤ G →+ second (ZMod m) G := change (ZMod m) G (1 : ZMod m)

theorem killed (a : second (ZMod m) G) : m • a = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod m),ZMod.natCast_self,zero_smul]

theorem reduce_zero [Module.Free ℤ (Ab G)] (a : second ℤ G) :
    reduce m G a = 0 ↔ ∃ b, a = m • b := by
  constructor
  · intro h
    have he : a ⊗ₜ[ℤ] (1 : ZMod m) = 0 := by
      apply (Coeff.bijective (ZMod m) G (ZMod m)).1
      rw [map_zero,natural_tmul]
      exact h
    apply (modQ_zero m a).mp
    rw [← detect_one m a,he,map_zero]
  · rintro ⟨b,rfl⟩
    rw [map_nsmul,killed]

theorem reduce_surj [Module.Free ℤ (Ab G)] : Function.Surjective (reduce m G) := by
  intro x
  obtain ⟨t,rfl⟩ := (Coeff.bijective (ZMod m) G (ZMod m)).2 x
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0,by rw [map_zero,map_zero]⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩
  | tmul a z =>
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective z
    let f := AddMonoidHom.mk' (fun v : ZMod m => change (ZMod m) G v a)
      (fun v w => change_add (ZMod m) v w a)
    refine ⟨n • a,?_⟩
    rw [map_zsmul,natural_tmul]
    exact (map_zsmul f n 1).symm.trans (congrArg f (zsmul_one n))

end Parafree.Pro.Homology.Simultaneous
