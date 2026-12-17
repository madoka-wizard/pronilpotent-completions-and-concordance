module

public import Parafree.LeadingWord
public import Parafree.ProBrackets
public import Parafree.HmlRelativePerfect
import Lean.Elab.Tactic.Omega

/-!
# Proposition 9.2 — Lower central length

The term indexed by n in Lean is the paper's term at n + 1. We express
length ω by strict descent at every finite stage and equality at ω.
-/

@[expose] public section

namespace Parafree.Paper

open Pro Pro.Homology.Revised
open scoped commutatorElement

variable {G : Type} [Group G] {m : ℕ}

/-- The (n+1)-st nilpotent quotient detects stabilization at γ_(n+1). -/
private theorem stable_iff (G : Type) [Group G] (n : ℕ) :
    lowerCentral G n = lowerCentral G (n+1) ↔
      lowerCentral (Stage G (n+1)) n = ⊥ := by
  rw [← Magnus.map_lower (quot G (n+1)) (QuotientGroup.mk'_surjective _) n,
    Subgroup.map_eq_bot_iff, quot, QuotientGroup.ker_mk']
  exact ⟨fun h => h.le, fun h => le_antisymm h
    (Subgroup.lowerCentralSeries_antitone ⊤ (Nat.le_succ n))⟩

private theorem stable_free (h : Genus G m) (n : ℕ) :
    lowerCentral G n = lowerCentral G (n+1) ↔
    lowerCentral (FreeGroup (Fin m)) n = lowerCentral (FreeGroup (Fin m)) (n+1) := by
  obtain ⟨e⟩ := h (n+1)
  rw [stable_iff, stable_iff]
  constructor
  · intro hn
    rw [← Magnus.map_lower e.toMonoidHom e.surjective n, hn, Subgroup.map_bot]
  · intro hn
    rw [← Magnus.map_lower e.symm.toMonoidHom e.symm.surjective n, hn, Subgroup.map_bot]

/-- Bracketing on the right by j gives the leading word i j ... j. -/
private theorem leading (i j : Fin m) (hij : i < j) (n : ℕ) :
    ∃ (x : FreeGroup (Fin m)) (w : List (Fin m)), w.length = n ∧ Magnus.Leads x (i :: w) := by
  induction n with
  | zero => exact ⟨_, [], rfl, Magnus.leads_letter i⟩
  | succ n ih =>
    obtain ⟨x, w, hw, hx⟩ := ih
    exact ⟨⁅x, FreeGroup.of j⁆, w ++ [j], by simp [hw],
      hx.bracket (Magnus.leads_letter j) (List.Lex.rel hij)⟩

private theorem strict_free (hm : 2 ≤ m) (n : ℕ) :
    lowerCentral (FreeGroup (Fin m)) n ≠ lowerCentral (FreeGroup (Fin m)) (n+1) := by
  obtain ⟨x, w, hw, hx⟩ := leading (m := m) ⟨0, by omega⟩ ⟨1, by omega⟩
    (show (0 : ℕ) < 1 by decide) n
  intro he
  have hx' := hx.mem
  rw [Magnus.weight, List.length_cons, hw, Nat.add_sub_cancel, he] at hx'
  exact hx.nonzero (Magnus.deep_of_mem hx' _ (by simp [hw]))

/-- The first equality occurs at 1 in rank zero, at 2 in rank one
and at ω in every larger rank. No compatibility of quotient maps is required. -/
theorem proposition92 [Group.FG G] (h : Genus G m) :
    (m = 0 → lowerCentral G 0 = lowerCentral G 1) ∧
    (m = 1 → lowerCentral G 0 ≠ lowerCentral G 1 ∧ lowerCentral G 1 = lowerCentral G 2) ∧
    (2 ≤ m → (∀ n, lowerCentral G n ≠ lowerCentral G (n+1)) ∧
      ⁅(⊤ : Subgroup G), Pro.Homology.Revised.residual G⁆ = Pro.Homology.Revised.residual G) := by
  refine ⟨?_, ?_, fun hm => ⟨fun n he => strict_free hm n ((stable_free h n).mp he), h.perfect⟩⟩
  · rintro rfl
    apply (stable_free h 0).mpr
    exact Subsingleton.elim _ _
  · rintro rfl
    have hc : lowerCentral (FreeGroup (Fin 1)) 1 = ⊥ :=
      Subgroup.lowerCentralSeries_one_eq_bot_iff.mpr inferInstance
    constructor
    · intro he
      have ht : (⊤ : Subgroup (FreeGroup (Fin 1))) = ⊥ :=
        ((stable_free h 0).mp he).trans hc
      exact top_ne_bot ht
    · apply (stable_free h 1).mpr
      exact le_antisymm (hc.le.trans bot_le)
        (Subgroup.lowerCentralSeries_antitone ⊤ (Nat.le_succ 1))

end Parafree.Paper
