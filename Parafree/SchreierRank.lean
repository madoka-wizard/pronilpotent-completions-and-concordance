module

public import Parafree.WreathLifts
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# The rank at normal subgroups of p-power index

This argument works using only finite groups. Both the lift count and
the ability to solve finite embedding problems descend to the subgroup.
-/

@[expose] public section

namespace Parafree

open Wreath

universe u v

variable {G : Type u} [Group G] {r p a : ℕ}

theorem CountsPLifts.normal (h : CountsPLifts.{u,max u v} G p r)
    (hp : p.Prime) (hr : 0 < r)
    (U : Subgroup G) [U.Normal] (hi : U.index = p ^ a) :
    CountsPLifts.{u,v} U p (1 + U.index * (r - 1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : U.FiniteIndex := Subgroup.finiteIndex_iff.mpr (hi ▸ pow_ne_zero a hp.ne_zero)
  have hQ : IsPGroup p (G ⧸ U) := IsPGroup.of_card ((U.index_eq_card).symm.trans hi)
  intro D B _ _ _ _ hD hB π hπ f
  let s := Transversal.choose U
  have hc := Nat.card_congr (s.liftsEquiv π f)
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun] at hc
  change Nat.card (HomLifts π f) * _ =
    Nat.card (HomLifts (project π (G ⧸ U)) (s.induce f 1)) * _ at hc
  rw [h _ _ (isPGroup hD hQ) (isPGroup hB hQ) _ (project_surjective hπ),
    card_project_ker, ← U.index_eq_card] at hc
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card π.ker ^ U.index from
    Nat.pow_pos Nat.card_pos)
  rw [hc, ← pow_mul, ← pow_succ, ← pow_add]
  congr 1
  rw [add_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr, add_comm]

theorem IsParafree.countsPLifts_normal [Nontrivial G] (h : IsParafree G r)
    (hp : p.Prime) (U : Subgroup G) [U.Normal] (hi : U.index = p ^ a) :
    CountsPLifts.{u,v} U p (1 + U.index * (r - 1)) :=
  (h.countsPLifts hp).normal hp h.rank_pos U hi

theorem IsParafree.card_hom_normal [Nontrivial G] (h : IsParafree G r)
    (hp : p.Prime) (U : Subgroup G) [U.Normal] (hi : U.index = p ^ a)
    (D : Type v) [Group D] [Finite D] (hD : IsPGroup p D) :
    Nat.card (U →* D) = Nat.card D ^ (1 + U.index * (r - 1)) :=
  (h.countsPLifts_normal hp U hi).card_hom D hD

/-- Natural-number valued count of characters modulo p to the power n. -/
theorem CountsPLifts.card_characters (h : CountsPLifts.{u,0} G p r)
    (hp : p.Prime) (n : ℕ) :
    Nat.card (G →* Multiplicative (ZMod (p ^ n))) = (p ^ n) ^ r := by
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hc : Nat.card (Multiplicative (ZMod (p ^ n))) = p ^ n :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)
  rw [h.card_hom _ (IsPGroup.of_card hc), hc]

theorem IsParafree.rank_unique {d : ℕ} (h : IsParafree G r) (h' : IsParafree G d) :
    r = d := by
  have a := (h.countsPLifts Nat.prime_two).card_characters Nat.prime_two 1
  have b := (h'.countsPLifts Nat.prime_two).card_characters Nat.prime_two 1
  exact Nat.pow_right_injective (a := 2) le_rfl (a.symm.trans b)

end Parafree
