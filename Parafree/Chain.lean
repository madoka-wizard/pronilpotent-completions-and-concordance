module

public import Parafree.RationalKernel

/-!
# The RFRS chain of §1

All properties of the proposed chain apart from separation follow from the
nilpotent quotient isomorphisms. Separation is characterized exactly by
residual p-finiteness.
-/

@[expose] public section

namespace Parafree

universe u v

variable {G : Type u} [Group G] {p r : ℕ}

/-- Rationally finite rationally solvable, with a specified filtration. -/
structure IsRFRSChain (H : ℕ → Subgroup G) : Prop where
  start : H 0 = ⊤
  descending : Antitone H
  normal : ∀ i, (H i).Normal
  finiteIndex : ∀ i, (H i).FiniteIndex
  separated : (⨅ i, H i) = ⊥
  rational : ∀ i, (rationalKernel (H i)).map (H i).subtype ≤ H (i + 1)

namespace IsParafree

variable [Group.FG G] [Nontrivial G] (h : IsParafree G r) (hp : p.Prime)

include h hp

theorem series_index (i : ℕ) : ∃ a : ℕ, (pSeries G p i).index = p ^ a := by
  induction i with
  | zero => exact ⟨0, by simp [pSeries]⟩
  | succ i ih =>
    obtain ⟨a, ha⟩ := ih
    let H := pSeries G p i
    let _ : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a hp.ne_zero)
    have hc := (h.countsPLifts_normal hp H ha).ker_index hp
    refine ⟨1 + H.index * (r - 1) + a, ?_⟩
    change ((evaluateAll H p).ker.map H.subtype).index = _
    rw [Subgroup.index_map_subtype, hc, pow_add p _ a]
    exact congrArg (p ^ (1 + H.index * (r - 1)) * ·) ha

theorem series_finiteIndex (i : ℕ) : (pSeries G p i).FiniteIndex := by
  obtain ⟨a, ha⟩ := h.series_index hp i
  exact Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a hp.ne_zero)

theorem series_lifts (i : ℕ) :
    CountsPLifts.{u,v} (pSeries G p i) p (1 + (pSeries G p i).index * (r - 1)) := by
  obtain ⟨_, ha⟩ := h.series_index hp i
  exact h.countsPLifts_normal hp _ ha

theorem series_betti (i : ℕ) :
    bettiOne (pSeries G p i) = 1 + (pSeries G p i).index * (r - 1) := by
  let _ := h.series_finiteIndex hp i
  exact (h.series_lifts hp i).bettiOne_eq hp

theorem series_betti_gt_one (hr : 2 ≤ r) (i : ℕ) : 1 < bettiOne (pSeries G p i) := by
  obtain ⟨a, ha⟩ := h.series_index hp i
  rw [h.series_betti hp i, ha]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.sub_pos_of_lt hr))

theorem series_step (i : ℕ) :
    (pSeries G p (i + 1)).index = p ^ bettiOne (pSeries G p i) * (pSeries G p i).index := by
  let _ := h.series_finiteIndex hp i
  rw [pSeries, pStep, Subgroup.index_map_subtype,
    (h.series_lifts hp i).ker_index hp, h.series_betti hp i]

theorem series_strict : StrictAnti (pSeries G p) := by
  apply strictAnti_nat_of_succ_lt
  intro i
  apply lt_of_le_of_ne (pStep_le _ _)
  intro he
  have heq : (pSeries G p (i + 1)).index = (pSeries G p i).index :=
    congrArg Subgroup.index he
  have hpos : 0 < bettiOne (pSeries G p i) := by
    rw [h.series_betti hp i]
    exact Nat.add_pos_left Nat.one_pos _
  obtain ⟨a, ha⟩ := h.series_index hp i
  rw [h.series_step hp i, ha] at heq
  exact (Nat.ne_of_gt (Nat.one_lt_pow hpos.ne' hp.one_lt))
    (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) (heq.trans (one_mul _).symm))

theorem series_powers (i : ℕ) (x : pSeries G p i) :
    x.val ∈ pSeries G p (i+1) ↔
      ∃ y : pSeries G p i, x * (y ^ p)⁻¹ ∈ commutator (pSeries G p i) := by
  let _ := h.series_finiteIndex hp i
  rw [← (h.series_lifts hp i).powers_commutator hp x, pSeries, mem_pStep,
    mem_evaluateAll_ker]
  exact ⟨fun ⟨_, hf⟩ => hf, fun hf => ⟨x.property, hf⟩⟩

theorem series_rational (i : ℕ) :
    (rationalKernel (pSeries G p i)).map (pSeries G p i).subtype ≤ pSeries G p (i+1) := by
  let _ := h.series_finiteIndex hp i
  exact Subgroup.map_mono ((h.series_lifts hp i).rationalKernel_le hp)

theorem series_rational_quotient (i : ℕ) :
    Nonempty (((pSeries G p i) ⧸ rationalKernel (pSeries G p i)) ≃*
      Multiplicative (Fin (bettiOne (pSeries G p i)) → ℤ)) := by
  let _ := h.series_finiteIndex hp i
  rw [h.series_betti hp i]
  exact (h.series_lifts hp i).rationalQuotient hp

theorem series_separated_iff :
    (⨅ n, pSeries G p n) = ⊥ ↔ ResiduallyP G p := by
  refine ⟨fun hs x hx => ?_, fun hres => hres.iInf_pSeries hp⟩
  have hex : ∃ n, x ∉ pSeries G p n := by
    by_contra! hmem
    have hh := Subgroup.mem_iInf.mpr hmem
    rw [hs, Subgroup.mem_bot] at hh
    exact hx hh
  obtain ⟨n, hn⟩ := hex
  obtain ⟨a, ha⟩ := h.series_index hp n
  let _ := h.series_finiteIndex hp n
  let H := pSeries G p n
  refine ⟨G ⧸ H, inferInstance, inferInstance, ?_, QuotientGroup.mk' H, ?_⟩
  · exact IsPGroup.of_card (n := a) (H.index_eq_card.symm.trans ha)
  · exact fun he => hn ((QuotientGroup.eq_one_iff _).mp he)

theorem isRFRSChain_iff : IsRFRSChain (pSeries G p) ↔ ResiduallyP G p :=
  ⟨fun hc => (h.series_separated_iff hp).mp hc.separated,
    fun hres => ⟨rfl, pSeries_antitone _ _, fun _ => inferInstance,
      h.series_finiteIndex hp, hres.iInf_pSeries hp, h.series_rational hp⟩⟩

end IsParafree

end Parafree
