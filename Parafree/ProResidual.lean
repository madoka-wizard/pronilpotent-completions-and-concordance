module

public import Parafree.ProSuccessive
public import Parafree.ProSupport
public import Parafree.CyclicIndex
import Lean.Elab.Tactic.Omega

/-!
# Finite p-tests at a single nilpotent level
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {p : ℕ}

open Magnus

theorem pindex_ker [Finite Q] (hp : p.Prime) (h : IsPGroup p Q) (f : G →* Q) :
    ∃ a : ℕ, f.ker.index = p ^ a := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Subgroup.index_ker]
  exact (h.to_subgroup _).exists_card_eq

theorem pfinite [Group.FG G] (hp : p.Prime) (t : ℕ) :
    ∃ a : ℕ, (pSeries G p t).index = p ^ a := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction t with
  | zero => exact ⟨0,by simp [pSeries]⟩
  | succ t ih =>
    obtain ⟨a,ha⟩ := ih
    let H := pSeries G p t
    let _ : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a hp.ne_zero)
    let _ : Finite (H →* Cp p) := finite_hom_of_fg
    have hc : IsPGroup p ((H →* Cp p) → Cp p) := by
      apply IsPGroup.of_card (n := Nat.card (H →* Cp p))
      rw [Nat.card_fun, Nat.card_congr (Multiplicative.toAdd : Cp p ≃ ZMod p),Nat.card_zmod]
    obtain ⟨b,hb⟩ := pindex_ker hp hc (evaluateAll H p)
    refine ⟨b+a,?_⟩
    change ((evaluateAll H p).ker.map H.subtype).index = _
    rw [Subgroup.index_map_subtype,hb,pow_add,show H.index = _ from ha]

def stageLevel (r n : ℕ) : Level (Stage (F r) n) r n where
  map := MonoidHom.id _
  surj := Function.surjective_id
  ker := MonoidHom.ker_id.trans (nil_stage _ _).symm

theorem stage_residual (hp : p.Prime) (r n : ℕ) : ResiduallyP (Stage (F r) n) p := by
  intro x hx
  let E := stageLevel r n
  have ht : ∃ t, x ∉ pSeries (Stage (F r) n) p t := by
    by_contra! h
    apply hx
    have hm : E.lift x ∈ lowerCentral (F r) n := by
      apply mem_lower_iff.mpr
      intro w hw
      apply int_zero_of_prime_power_cast hp
      intro k
      obtain ⟨t,ht⟩ := E.vanishes hp k le_rfl
      exact ht _ (h t) w (by omega)
    exact (E.proj_lift x).symm.trans (quot_eq_one.mpr hm)
  obtain ⟨t,ht⟩ := ht
  let U := pSeries (Stage (F r) n) p t
  obtain ⟨a,ha⟩ := pfinite (G := Stage (F r) n) hp t
  let _ : U.FiniteIndex := Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a hp.ne_zero)
  exact ⟨_ ⧸ U,inferInstance,inferInstance,IsPGroup.of_card (U.index_eq_card.symm.trans ha),
    QuotientGroup.mk' U,fun he => ht ((QuotientGroup.eq_one_iff _).mp he)⟩

variable {α : Type u}

theorem finite_test (hp : p.Prime) {x : Completion (FreeGroup α)} (hx : x ≠ 1) :
    ∃ (B : Type) (_ : Group B) (_ : Finite B), IsPGroup p B ∧
      ∃ f : Completion (FreeGroup α) →* B, FiniteLevel f ∧ f x ≠ 1 := by
  obtain ⟨n,hn⟩ := separate hx
  obtain ⟨r,g,hg⟩ := finite_coordinate hn
  obtain ⟨B,hB,hf,ht,f,h⟩ := stage_residual hp r n _ hg
  exact ⟨B,hB,hf,ht,(f.comp (proj _ n)).comp (induced g),
    (FiniteLevel.comp (f := proj _ n) ⟨n,le_rfl⟩ f).induced g,h⟩

theorem residual (α : Type u) (p : ℕ) (hp : p.Prime) :
    ResiduallyP (Completion (FreeGroup α)) p := by
  intro x hx
  obtain ⟨B,hB,hf,ht,f,_,h⟩ := finite_test hp hx
  let e : B ≃* ULift.{u} B := MulEquiv.ulift.symm
  exact ⟨_,inferInstance,inferInstance,ht.of_equiv e,e.toMonoidHom.comp f,
    fun he => h (e.injective (he.trans (map_one e).symm))⟩

theorem residual_sub {e : G →* Completion (FreeGroup α)} (he : Function.Injective e)
    (p : ℕ) (hp : p.Prime) : ResiduallyP G p := by
  intro x hx
  obtain ⟨B,hB,hf,ht,f,_,h⟩ := finite_test hp (show e x ≠ 1 from
    fun h => hx (he (h.trans (map_one _).symm)))
  let t : B ≃* ULift.{u} B := MulEquiv.ulift.symm
  exact ⟨_,inferInstance,inferInstance,ht.of_equiv t,t.toMonoidHom.comp (f.comp e),
    fun h' => h (t.injective (h'.trans (map_one t).symm))⟩

end Parafree.Pro
