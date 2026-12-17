module

public import Parafree.Characters

/-!
# The mod-p derived series

The recursion is written using all characters to the cyclic group of order p.
Functoriality gives characteristic subgroups. We prove that the series
terminates on each finite p-group by using a maximal subgroup.
-/

@[expose] public section

namespace Parafree

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {p : ℕ}

abbrev Cp (p : ℕ) := Multiplicative (ZMod p)

def evaluateAll (G : Type u) [Group G] (p : ℕ) : G →* ((G →* Cp p) → Cp p) :=
  MonoidHom.pi fun f => f

def pStep (p : ℕ) (H : Subgroup G) : Subgroup G :=
  (evaluateAll H p).ker.map H.subtype

def pSeries (G : Type u) [Group G] (p : ℕ) : ℕ → Subgroup G
  | 0 => ⊤
  | n + 1 => pStep p (pSeries G p n)

theorem mem_pStep {H : Subgroup G} {x : G} :
    x ∈ pStep p H ↔ ∃ hx : x ∈ H, ∀ f : H →* Cp p, f ⟨x, hx⟩ = 1 := by
  constructor
  · intro h
    obtain ⟨⟨y, hy⟩, hF, rfl⟩ := Subgroup.mem_map.mp h
    exact ⟨hy, fun f => congrFun (MonoidHom.mem_ker.mp hF) f⟩
  · rintro ⟨hx, h⟩
    exact Subgroup.mem_map.mpr ⟨⟨x, hx⟩, MonoidHom.mem_ker.mpr (funext h), rfl⟩

theorem pStep_le (p : ℕ) (H : Subgroup G) : pStep p H ≤ H :=
  Subgroup.map_subtype_le _

theorem pSeries_antitone (G : Type u) [Group G] (p : ℕ) : Antitone (pSeries G p) :=
  antitone_nat_of_succ_le (fun _ => pStep_le _ _)

theorem pStep_functorial {H : Subgroup G} {U : Subgroup Q}
    (f : G →* Q) (h : H ≤ U.comap f) : pStep p H ≤ (pStep p U).comap f := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := mem_pStep.mp hx
  let g : H →* U := (f.comp H.subtype).codRestrict U (fun y => h y.property)
  exact mem_pStep.mpr ⟨h h₁, fun φ => h₂ (φ.comp g)⟩

theorem pSeries_functorial (p : ℕ) (f : G →* Q) (n : ℕ) :
    pSeries G p n ≤ (pSeries Q p n).comap f := by
  induction n with
  | zero => simp [pSeries]
  | succ n ih => exact pStep_functorial f ih

instance pSeries_characteristic (G : Type u) [Group G] (p n : ℕ) :
    (pSeries G p n).Characteristic :=
  Subgroup.characteristic_iff_le_comap.mpr fun e => pSeries_functorial p e.toMonoidHom n

theorem pStep_lt_of_nontrivial_character {H : Subgroup G}
    (f : H →* Cp p) (hf : f ≠ 1) : pStep p H < H := by
  refine lt_of_le_not_ge (pStep_le _ _) (fun h => hf ?_)
  apply MonoidHom.ext
  intro y
  obtain ⟨_, h'⟩ := mem_pStep.mp (h y.property)
  exact h' f

theorem finite_p_group_character [Finite Q] [Nontrivial Q]
    (hp : p.Prime) (hQ : IsPGroup p Q) :
    ∃ f : Q →* Cp p, Function.Surjective f := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Group.IsNilpotent Q := hQ.isNilpotent
  obtain ⟨M, hM⟩ := IsCoatomic.exists_coatom (Subgroup Q)
  let _ : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  let _ : Nontrivial (Q ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM.1
  let _ : IsSimpleGroup (Q ⧸ M) := by
    refine IsSimpleGroup.mk (fun S _ => ?_)
    have hl : M ≤ S.comap (QuotientGroup.mk' M) :=
      (QuotientGroup.ker_mk' M).symm.le.trans (MonoidHom.ker_le_comap _ S)
    rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) S]
    rcases hl.eq_or_lt with he | ht
    · exact Or.inl (he ▸ QuotientGroup.map_mk'_self M)
    · rw [hM.lt_iff.mp ht, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]
      exact Or.inr rfl
  have hquot := hQ.to_quotient M
  let _ := hquot.isNilpotent
  have hprime : (Nat.card (Q ⧸ M)).Prime := IsSimpleGroup.prime_card
  have hcard : Nat.card (Q ⧸ M) = p :=
    ((Nat.prime_dvd_prime_iff_eq hp hprime).mp
      (hquot.card_eq_or_dvd.resolve_left hprime.ne_one)).symm
  have hc : Nat.card (Cp p) = p :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)
  let e := mulEquivOfPrimeCardEq hcard hc
  exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' M),
    e.surjective.comp (QuotientGroup.mk'_surjective M)⟩

theorem finite_p_group_step [Finite Q] (hp : p.Prime) (hQ : IsPGroup p Q)
    (H : Subgroup Q) (hH : H ≠ ⊥) : pStep p H < H := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := H.nontrivial_iff_ne_bot.mpr hH
  obtain ⟨f, hf⟩ := finite_p_group_character hp (hQ.to_subgroup H)
  apply pStep_lt_of_nontrivial_character f
  intro he
  obtain ⟨y, hy⟩ := exists_ne (1 : Cp p)
  obtain ⟨x, rfl⟩ := hf y
  exact hy (DFunLike.congr_fun he x)

theorem pSeries_terminates [Finite Q] (hp : p.Prime) (hQ : IsPGroup p Q) :
    ∃ n, pSeries Q p n = ⊥ := by
  by_contra! h
  have descent (n : ℕ) : Nat.card (pSeries Q p (n+1)) < Nat.card (pSeries Q p n) := by
    have hl := finite_p_group_step hp hQ _ (h n)
    exact lt_of_not_ge (fun hge => hl.ne (Subgroup.eq_of_le_of_card_ge hl.le hge))
  have bound (n : ℕ) : Nat.card (pSeries Q p n) + n ≤ Nat.card (pSeries Q p 0) := by
    induction n with
    | zero => simp
    | succ n ih => have := descent n; omega
  have := bound (Nat.card (pSeries Q p 0) + 1)
  omega

theorem pSeries_le_ker [Finite Q] (hp : p.Prime) (hQ : IsPGroup p Q) (f : G →* Q) :
    ∃ n, pSeries G p n ≤ f.ker := by
  obtain ⟨n, hn⟩ := pSeries_terminates hp hQ
  refine ⟨n, fun _ hx => ?_⟩
  have h := pSeries_functorial p f n hx
  rw [hn] at h
  exact h

theorem ResiduallyP.iInf_pSeries (h : ResiduallyP G p) (hp : p.Prime) :
    (⨅ n, pSeries G p n) = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  by_contra hne
  obtain ⟨Q, h₁, h₂, hQ, f, hf⟩ := h x hne
  obtain ⟨n, hn⟩ := pSeries_le_ker hp hQ f
  exact hf (hn (Subgroup.mem_iInf.mp hx n))

end Parafree
