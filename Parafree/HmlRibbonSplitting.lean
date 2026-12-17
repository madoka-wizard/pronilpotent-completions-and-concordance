module

public import Parafree.HmlLocalIndicability
public import Parafree.HmlGConsequences
import Lean.Elab.Tactic.Omega

/-!
# Free indecomposability in Theorem G(i)
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Revised.Ribbon

open Set Magnus


open Monoid.Coprod RibbonBlock

variable {G A B : Type} [Group G] [Group A] [Group B] {m : ℕ}

theorem free_quotient_of_characters (a : A →* Multiplicative ℤ)
    (b : B →* Multiplicative ℤ) (ha : Function.Surjective a) (hb : Function.Surjective b) :
    ∃ f : Monoid.Coprod A B →* F, Function.Surjective f := by
  let l := (zpowersHom F (FreeGroup.of 0)).comp a
  let r := (zpowersHom F (FreeGroup.of 1)).comp b
  let f := Monoid.Coprod.lift l r
  refine ⟨f,MonoidHom.range_eq_top.mp (top_unique ?_)⟩
  rw [← FreeGroup.closure_range_of (Fin 2),Subgroup.closure_le,Set.range_subset_iff]
  intro i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl
  · obtain ⟨x,hx⟩ := ha (Multiplicative.ofAdd 1)
    refine ⟨Monoid.Coprod.inl x,?_⟩
    unfold f l
    rw [lift_apply_inl,MonoidHom.comp_apply,hx,zpowersHom_apply]
    exact zpow_one _
  obtain ⟨x,hx⟩ := hb (Multiplicative.ofAdd 1)
  refine ⟨Monoid.Coprod.inr x,?_⟩
  unfold f r
  rw [lift_apply_inr,MonoidHom.comp_apply,hx,zpowersHom_apply]
  exact zpow_one _

def Indecomposable (K : Type) [Group K] : Prop :=
  ∀ (P Q : Type) [Group P] [Group Q] [Nontrivial P] [Nontrivial Q],
    IsEmpty (K ≃* Monoid.Coprod P Q)

theorem no_free_splitting (h : IsParafree G m) (hc : CorankOne G) :
    Indecomposable G := by
  intro P Q _ _ _ _
  refine ⟨fun e => ?_⟩
  obtain ⟨a,ha⟩ := subgroup_onto_int h (e.symm.toMonoidHom.comp Monoid.Coprod.inl)
    (e.symm.injective.comp inl_injective)
  obtain ⟨b,hb⟩ := subgroup_onto_int h (e.symm.toMonoidHom.comp Monoid.Coprod.inr)
    (e.symm.injective.comp inr_injective)
  obtain ⟨f,hf⟩ := free_quotient_of_characters a b ha hb
  exact hc.2 (f.comp e.toMonoidHom) (hf.comp e.surjective)

theorem theoremG_i_indecomposable (m : ℕ) (hm : 2 ≤ m) :
    ∃ (K : Type) (_ : Group K), Group.FG K ∧
      (∃ v : FreeGroup (Fin m) →* K, Orr.Stages v) ∧
      Subsingleton (Surface.second ℤ K) ∧ CorankOne K ∧ Properties (red K) m ∧
      Indecomposable (red K) := by
  obtain ⟨K,k,hg,hs,hh,hc,hp⟩ := theoremG_i_groups m hm
  exact ⟨K,k,hg,hs,hh,hc,hp,no_free_splitting hp.1 hp.2.1⟩

theorem tangle_indecomposable {β : Type} [Finite β]
    (a b : β → Fin m) (hm : 2 ≤ m) (hc : Covers a b) [Group.FG G]
    (q : G →* Model a b) (hq : Function.Surjective q)
    (h₁ : CategoryTheory.IsIso (Orr.inducedH q 1)) : Indecomposable (red G) := by
  have hp := (tangle_quotient a b hm hc q hq h₁).2.2.1
  exact no_free_splitting hp.1 hp.2.1

end Parafree.Pro.Homology.Revised.Ribbon

end

