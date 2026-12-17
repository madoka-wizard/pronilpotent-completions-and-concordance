module

public import Parafree.HmlFinitelyMany
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Lean.Elab.Tactic.Omega

/-!
# Comparing finite tests via a central subgroup of order p
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Retraction

universe u v

variable {α G : Type u} [Group G] {Q : Type v} [Group Q] {p : ℕ} [Fact p.Prime]

theorem central_piece [Finite Q] [Nontrivial Q] (hp : IsPGroup p Q) :
    ∃ Z : Subgroup Q, Z ≤ Subgroup.center Q ∧ Nat.card Z = p := by
  let _ := hp.center_nontrivial
  have hd := (hp.to_subgroup (Subgroup.center Q)).card_eq_or_dvd.resolve_left
    (ne_of_gt Finite.one_lt_card)
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p hd
  exact ⟨Subgroup.zpowers z.val,Subgroup.zpowers_le.mpr z.property,
    (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe z).trans hz)⟩

theorem central_normal {Z : Subgroup Q} (hz : Z ≤ Subgroup.center Q) : Z.Normal :=
  ⟨fun z h g => by
    rw [Subgroup.mem_center_iff.mp (hz h) g,mul_assoc,mul_inv_cancel,mul_one]
    exact h⟩

theorem smaller [Finite Q] {Z : Subgroup Q} [Z.Normal] (hz : Nat.card Z = p) :
    Nat.card (Q ⧸ Z) < Nat.card Q := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Z,hz]
  exact lt_mul_of_one_lt_right Nat.card_pos (Fact.out : p.Prime).one_lt

def delta {Z : Subgroup Q} (hc : Z ≤ Subgroup.center Q) (f g : G →* Q)
    (h : ∀ a, f a * (g a)⁻¹ ∈ Z) : G →* Z where
  toFun a := ⟨_,h a⟩
  map_one' := Subtype.ext (show f 1 * (g 1)⁻¹ = 1 by rw [map_one,map_one,inv_one,mul_one])
  map_mul' a b := by
    apply Subtype.ext
    change f (a*b) * (g (a*b))⁻¹ = f a * (g a)⁻¹ * (f b * (g b)⁻¹)
    have he := Subgroup.mem_center_iff.mp (hc (h b)) (g a)⁻¹
    rw [map_mul,map_mul,mul_inv_rev,mul_assoc (f a) (g a)⁻¹,he]
    simp only [mul_assoc]

theorem compare_char {Z : Subgroup Q} (hc : Z ≤ Subgroup.center Q) (hz : Nat.card Z = p)
    {f g : G →* Q} (h : ∀ a, f a * (g a)⁻¹ ∈ Z)
    {e : G →* P α} (hf : Small p e f) (hg : Small p e g) :
    ∃ t : G →* Cp p, Small p e t ∧ ∀ x, t x = 1 → f x = g x := by
  let k := mulEquivOfPrimeCardEq hz (show Nat.card (Cp p) = p from
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p))
  let d := delta hc f g h
  have hd : Small p e d := (hf.prod hg).of_ker fun x hx => by
    have hu := MonoidHom.mem_ker.mp hx
    have hx₁ : f x = 1 := congrArg Prod.fst hu
    have hx₂ : g x = 1 := congrArg Prod.snd hu
    exact Subtype.ext (show f x * (g x)⁻¹ = 1 by rw [hx₁,hx₂,inv_one,mul_one])
  refine ⟨_,hd.comp k.toMonoidHom,fun x he => ?_⟩
  have ht : d x = 1 := k.injective (he.trans (map_one k).symm)
  exact mul_inv_eq_one.mp (congrArg Subtype.val ht)

end Parafree.Pro.Homology.Retraction
