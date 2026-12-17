module

public import Parafree.MagnusMod
public import Parafree.Chain
import Lean.Elab.Tactic.Omega

/-!
# Residual p-finiteness and an RFRS chain for parafree groups
-/

@[expose] public section

namespace Parafree

universe u

open Magnus

variable {G : Type u} [Group G] {r p : ℕ}

theorem int_zero_of_prime_power_cast (hp : p.Prime) {z : ℤ}
    (h : ∀ k : ℕ, (z : ZMod (p^k)) = 0) : z = 0 := by
  by_contra hn
  have huge (k : ℕ) : k < p^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have h₂ : p^k * 2 ≤ p^k * p := Nat.mul_le_mul_left _ hp.two_le
      omega
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd z _).mp (h z.natAbs)
  have he : p ^ z.natAbs ∣ z.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact (huge z.natAbs).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) he)

theorem IsParafree.pSeries_separated (h : IsParafree G r) (hp : p.Prime) :
    (⨅ n, pSeries G p n) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr ?_
  intro x hx
  by_contra hn
  obtain ⟨n,hx'⟩ := exists_depth h hn
  obtain ⟨E⟩ := level_nonempty h n
  obtain ⟨a,ha,hl⟩ := E.leads le_rfl hx'
  apply hl.nonzero
  apply int_zero_of_prime_power_cast hp
  intro k
  obtain ⟨t,ht⟩ := E.vanishes hp k le_rfl
  exact ht _ (Subgroup.mem_iInf.mp hx t) a ha.le

theorem IsParafree.residuallyP [Group.FG G] (h : IsParafree G r) (p : ℕ) (hp : p.Prime) :
    ResiduallyP G p := by
  rcases subsingleton_or_nontrivial G with ht | hnt
  · exact fun x hx => False.elim (hx (ht.elim x _))
  exact (h.series_separated_iff hp).mp (h.pSeries_separated hp)

theorem IsParafree.isRFRSChain [Group.FG G] [Nontrivial G]
    (h : IsParafree G r) (hp : p.Prime) : IsRFRSChain (pSeries G p) :=
  (h.isRFRSChain_iff hp).mpr (h.residuallyP p hp)

end Parafree
