module

public import Parafree.RegularPair
public import Parafree.MagnusResidual
public import Parafree.CyclicIndex
import Lean.Elab.Tactic.Omega

/-!
# Testing the height of a conjugator using regular modules
-/

@[expose] public section

namespace Parafree.Height

universe u v

open Fractions

variable {G : Type u} [Group G] {Q : Type u} [Group Q] {p r : ℕ}
    {χ : G →* Multiplicative ℤ} {b t x y : G}
    {M : Type v} [Group M] {ι : M →* G}

theorem projection (hp : p.Prime)
    (h : ∀ (Q : Type u) [Group Q] [Fintype Q], IsPGroup p Q →
      ∀ q : G →* Q, χ.ker ≤ q.ker → q x = q y) : χ x = χ y := by
  classical
  apply Multiplicative.toAdd.injective
  apply sub_eq_zero.mp
  apply int_zero_of_prime_power_cast hp
  intro k
  let _ : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let Q := ULift.{u} (Cp (p^k))
  let _ : Fintype Q := Fintype.ofFinite Q
  have hc : IsPGroup p Q := IsPGroup.of_card (n := k)
    ((Nat.card_congr Equiv.ulift).trans
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)))
  let q : G →* Q :=
    { toFun g := ⟨cyclicReduction χ (p^k) g⟩
      map_one' := by simp; rfl
      map_mul' := by intro a b;simp; rfl }
  have hq : χ.ker ≤ q.ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    exact congrArg ULift.up (MonoidHom.mem_ker.mp (ker_le_cyclicCover χ (p^k) hg))
  rw [Int.cast_sub,sub_eq_zero]
  exact congrArg (fun a : Q => a.down.toAdd) (h Q hc q hq)

theorem move_cross {q : G →* Q} {d : G → GroupRing Q p}
    (hd : Cross ((regular Q p).comp q) d) (hb : q b = 1) (g : G) :
    d (g*b*g⁻¹) = regular Q p (q g) * d b := by
  have he : q (g*b*g⁻¹) = 1 := by rw [map_mul,map_mul,map_inv,hb,mul_one,mul_inv_cancel]
  have h := hd (g*b*g⁻¹) g
  rw [inv_mul_cancel_right,hd,MonoidHom.comp_apply,MonoidHom.comp_apply,he,
    map_one,one_mul,add_comm (d (g*b*g⁻¹))] at h
  exact (add_left_cancel h).symm

theorem coordinate {q : G →* Q} (hq : ∀ i, q (ι i) = 1)
    {d : G → GroupRing Q p} (hd : Cross ((regular Q p).comp q) d) (z : Q) :
    ∃ f : M →* Cp p, ∀ i, (f i).toAdd = (d (ι i)).coeff z := by
  let c (i : M) := Multiplicative.ofAdd ((d (ι i)).coeff z)
  have hc (i j : M) : c (i*j) = c i * c j := by
    apply Multiplicative.toAdd.injective
    simp only [c,map_mul,hd (ι i) (ι j),MonoidHom.comp_apply,hq,map_one,one_mul,
      MonoidAlgebra.coeff_add,Finsupp.add_apply,toAdd_mul,toAdd_ofAdd]
  refine ⟨⟨⟨c,?_⟩,hc⟩,fun i => rfl⟩
  have h := hc 1 1
  rw [one_mul] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

end Parafree.Height
