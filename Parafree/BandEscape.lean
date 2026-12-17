module

public import Parafree.BandRefine
public import Parafree.HeightCriterion
import Lean.Elab.Tactic.Omega

/-!
# Uniform separation from the pointwise height obstruction
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

variable {α : G ≃* G} {Y B : Finset G}

variable {D₀ : Subgroup G} {n : ℕ}

variable {a d : D} {m : ℕ}

open Factor

variable {g j : G}

theorem Banded.strict_level (h : Banded α U) (hr : ResiduallyP G 2)
    (hu : U.FG) (he : Height.Escapes α) (n : ℕ) :
    ∃ m > n, ∀ g ∈ band α U m, returnGroup α U m g ≠ ⊥ →
      ∃ j ∈ band α U n, returnGroup α U m g < returnGroup α U n j := by
  let _ := (Group.fg_iff_subgroup_fg U).mpr hu
  let _ : Finite (U →* Cp 2) := finite_hom_of_fg
  let T := {A : Set (U →* Cp 2) | ∃ g ∈ band α U n, returnGroup α U n g ≠ ⊥ ∧
    ann U (returnGroup α U n g) = A}
  have hex (t : T) : ∃ g ∈ band α U n, ann U (returnGroup α U n g) = t.val ∧
      ∃ b ∈ returnGroup α U n g, b ≠ 1 := by
    obtain ⟨g,hg,hn,ha⟩ := t.property
    exact ⟨g,hg,ha,some_nontrivial hn⟩
  choose v hv ha b hb hb' using hex
  have hf := Set.finite_iUnion fun t : T => he U hu (b t) (hb' t)
  obtain ⟨k,hk⟩ := hf.bddAbove
  let m := k+n+1
  have hm : n < m := by unfold m;omega
  refine ⟨m,hm,?_⟩
  intro g hg hn
  obtain ⟨j,hj,h₁⟩ := h.refine_le hg hn hm.le
  refine ⟨j,hj,h₁,?_⟩
  intro h₂
  have hn' : returnGroup α U n j ≠ ⊥ := fun e => hn (bot_unique (h₁.trans e.le))
  let t : T := ⟨_,j,hj,hn',rfl⟩
  have hv' : ann U (returnGroup α U n j) ⊆ ann U (returnGroup α U n (v t)) :=
    (ha t).symm.le
  have hn'' : returnGroup α U n (v t) ≠ ⊥ := by
    intro e
    have hh := hb t
    rw [e,Subgroup.mem_bot] at hh
    exact hb' t hh
  obtain ⟨a,_,h₃⟩ := h.related hr (hv t) hj hn'' hv'
  have hh := (in_return.mp (h₂ (h₃ _ (hb t)))).2
  have hmk : m ≤ k := by
    apply hk
    refine Set.mem_iUnion.mpr ⟨t,g*(α^m) a,?_⟩
    rw [map_mul,map_mul,map_inv] at hh
    simpa only [mul_inv_rev,mul_assoc] using hh
  unfold m at hmk
  omega

theorem Banded.separated (h : Banded α U) (hr : ResiduallyP G 2)
    (hu : U.FG) (he : Height.Escapes α) :
    ∃ m > 0, ∀ g ∈ band α U m, ∀ x ∈ U, g * (α^m) x * g⁻¹ ∈ U → x = 1 := by
  let _ := (Group.fg_iff_subgroup_fg U).mpr hu
  let _ : Finite (U →* Cp 2) := finite_hom_of_fg
  have hkey (k : ℕ) : ∃ m > 0, ∀ g ∈ band α U m, returnGroup α U m g ≠ ⊥ →
      k ≤ (ann U (returnGroup α U m g)).ncard := by
    induction k with
    | zero => exact ⟨1,Nat.one_pos,fun _ _ _ => Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨n,hn,hN⟩ := ih
      obtain ⟨m,hm,hM⟩ := h.strict_level hr hu he n
      refine ⟨m,hn.trans hm,?_⟩
      intro g hg hg'
      obtain ⟨j,hj,hl⟩ := hM g hg hg'
      have hn' : returnGroup α U n j ≠ ⊥ := fun e => hg' (bot_unique (hl.le.trans e.le))
      have hlt := ann_strict hr (h.retracts hg) (h.retracts hj) hl
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (hN j hj hn') (Set.ncard_lt_ncard hlt (Set.toFinite _)))
  obtain ⟨m,hm,hM⟩ := hkey (Nat.card (U →* Cp 2) + 1)
  refine ⟨m,hm,?_⟩
  intro g hg x hx hw
  have hm' := in_return.mpr (And.intro hx hw)
  by_contra hn
  have hne : returnGroup α U m g ≠ ⊥ := fun he => hn (Subgroup.mem_bot.mp (he ▸ hm'))
  exact Nat.not_succ_le_self _ ((hM _ hg hne).trans (Set.ncard_le_card _))

end Parafree.Coherence
