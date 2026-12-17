module

public import Parafree.DiagramPaths
import Lean.Elab.Tactic.Omega

/-!
# Existence of a diagram of minimum size
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable [IsFreeGroup G] {U V W : Subgroup G} {P : Finset G} {n : ℕ}

namespace Diagram

variable {A : Finset ℕ} {E : Finset (Edge G)} {e b : Edge G} {w : ℕ → G}


open scoped Classical

variable {Y : Finset G}

theorem finite_loops (ho : 1 ∈ P) (hy : (Y : Set G) ⊆ V) :
    ∃ (A : Finset ℕ) (E : Finset (Edge G)), Frame P A E ∧
      E.card ≤ Y.card + A.card ∧ (∃ w, InGroup V E w) ∧
      ∀ (W : Subgroup G) (w : ℕ → G), InGroup W E w → (Y : Set G) ⊆ W := by
  induction Y using Finset.induction_on with
  | empty =>
    refine ⟨∅,∅,⟨?_,?_⟩,by simp,⟨fun _ => 1,?_⟩,?_⟩
    · simp
    · simp [Connected]
    · simp [InGroup]
    simp
  | @insert x S hx ih =>
    rw [Finset.coe_insert,Set.insert_subset_iff] at hy
    obtain ⟨A,E,hframe,hc,⟨w,hw⟩,hforce⟩ := ih hy.2
    obtain ⟨B,F,hF,hnum,hsol,h⟩ := hframe.loop ho hw hy.1
    refine ⟨B,F,hF,?_,hsol,?_⟩
    · rw [Finset.card_insert_of_notMem hx]
      omega
    intro W u hu
    obtain ⟨he,hx'⟩ := h W u hu
    rw [Finset.coe_insert]
    exact Set.insert_subset hx' (hforce W u he)

structure Minimal (U V : Subgroup G) (P : Finset G) (n : ℕ)
    (A : Finset ℕ) (E : Finset (Edge G)) : Prop extends Presents U V P A E where
  bound : E.card ≤ n + A.card
  minimal : ∀ {B F}, Presents U V P B F → F.card ≤ n + B.card → E.card ≤ F.card

theorem minimal_exists (ho : 1 ∈ P) (hy : Generates U V Y) :
    ∃ A E, Minimal U V P Y.card A E := by
  have hex : ∃ n, ∃ A E, Presents U V P A E ∧ E.card ≤ Y.card + A.card ∧ E.card = n := by
    obtain ⟨A,E,hf,hb,hs,h⟩ := finite_loops ho hy.mem
    exact ⟨E.card,A,E,⟨hf,hy.le,hs,fun hle w hw => hy.least hle (h _ w hw)⟩,hb,rfl⟩
  obtain ⟨A,E,h,hc,he⟩ := Nat.find_spec hex
  refine ⟨A,E,h,hc,?_⟩
  intro B F hf hb
  rw [he]
  exact Nat.find_min' hex ⟨B,F,hf,hb,rfl⟩

end Diagram

end Parafree.Coherence
