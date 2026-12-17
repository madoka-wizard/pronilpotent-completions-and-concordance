module

public import Parafree.Chain
import Lean.Elab.Tactic.Omega

/-!
# Lifting to finite p-groups from arbitrary p-open subgroups
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {Q : Type u} [Group Q] {p r : ℕ}


def Lifts (G : Type u) [Group G] (p : ℕ) : Prop :=
  ∀ (D B : Type u) [Group D] [Group B] [Finite D] [Finite B],
    IsPGroup p D → IsPGroup p B →
    ∀ (π : D →* B), Function.Surjective π → ∀ f : G →* B, ∃ F : G →* D, π.comp F = f

theorem Lifts.of_equiv {K : Type u} [Group K] (e : G ≃* K) (h : Lifts G p) : Lifts K p := by
  intro D B _ _ _ _ hD hB π hπ f
  obtain ⟨F,hF⟩ := h D B hD hB π hπ (f.comp e.toMonoidHom)
  refine ⟨F.comp e.symm.toMonoidHom,?_⟩
  ext x
  simpa using DFunLike.congr_fun hF (e.symm x)

theorem maximal_normal [Finite Q] (hp : p.Prime) (hq : IsPGroup p Q)
    {C : Subgroup Q} (hc : C ≠ ⊤) :
    ∃ M : Subgroup Q, C ≤ M ∧ M.Normal ∧ M ≠ ⊤ := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Group.IsNilpotent Q := hq.isNilpotent
  obtain he | ⟨M,hm,hcm⟩ := eq_top_or_exists_le_coatom C
  · exact False.elim (hc he)
  exact ⟨M,hcm,Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hm,hm.1⟩

theorem open_lifts_aux (hp : p.Prime) (n : ℕ)
    (Q : Type u) [Group Q] [Finite Q] (hq : IsPGroup p Q) (hn : Nat.card Q = n)
    (G : Type u) [Group G] {r : ℕ} (hr : 0 < r) (h : CountsPLifts.{u,u} G p r)
    (f : G →* Q) (C : Subgroup Q) : Lifts (C.comap f) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction n using Nat.strong_induction_on generalizing G Q r with
  | h n ih =>
    by_cases hc : C = ⊤
    · subst C
      rw [Subgroup.comap_top]
      apply Lifts.of_equiv Subgroup.topEquiv.symm
      exact fun _ _ _ _ _ _ hD hB π hπ f => h.exists_lift hD hB π hπ f
    obtain ⟨M,hcm,hm,hm'⟩ := maximal_normal hp hq hc
    let U := M.comap f
    let q := (QuotientGroup.mk' M).comp f
    have hu : U = q.ker := by
      ext x
      exact (QuotientGroup.eq_one_iff (N := M) (f x)).symm
    obtain ⟨a,ha⟩ := IsPGroup.iff_card.mp ((hq.to_quotient M).to_subgroup q.range)
    have hidx : U.index = p ^ a := by rw [hu,Subgroup.index_ker]; exact ha
    have h' : CountsPLifts.{u,u} U p (1 + U.index * (r-1)) :=
      h.normal hp hr U hidx
    let t : U →* M := (f.comp U.subtype).codRestrict M (fun x => x.property)
    have hlt : Nat.card M < n := by
      rw [← hn]
      have hle : Nat.card M ≤ Nat.card Q := Nat.card_le_card_of_injective _ M.subtype_injective
      refine lt_of_le_of_ne hle fun he => hm' ?_
      apply Subgroup.eq_of_le_of_card_ge le_top
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv,he]
    have hL : Lifts ((C.subgroupOf M).comap t) p :=
      ih _ hlt M (hq.to_subgroup M) rfl U (Nat.add_pos_left Nat.one_pos _) h' t _
    have he : (C.subgroupOf M).comap t = (C.comap f).subgroupOf U := by
      ext x
      rfl
    rw [he] at hL
    exact hL.of_equiv (Subgroup.subgroupOfEquivOfLe (Subgroup.comap_mono hcm))

theorem open_lifts [Finite Q] (hp : p.Prime) (hq : IsPGroup p Q)
    (hr : 0 < r) (h : CountsPLifts.{u,u} G p r)
    (f : G →* Q) (C : Subgroup Q) : Lifts (C.comap f) p :=
  open_lifts_aux hp _ Q hq rfl G hr h f C

end Parafree.Fractions
