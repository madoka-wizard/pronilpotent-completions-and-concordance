module

public import Parafree.DiagramCrossing
import Lean.Elab.Tactic.Omega

/-!
# Spanning forests and normalized weights
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable [IsFreeGroup G] {U V W : Subgroup G} {P : Finset G} {n : ℕ}

namespace Diagram

variable {A : Finset ℕ} {E : Finset (Edge G)} {e b : Edge G} {w : ℕ → G}


open scoped Classical

variable {K : Finset ℕ} {Z : Finset (Edge G)}

theorem Growing.finish (h : Growing P V E K Z w) (hf : Frame P A E)
    (hK : K ⊆ A) : ∃ T u, Growing P V E A T u := by
  generalize hx : A.card - K.card = n
  induction n using Nat.strong_induction_on generalizing K Z w with
  | h n ih =>
    by_cases hn : A ⊆ K
    · have h' := Finset.Subset.antisymm hn hK
      rw [h'];exact ⟨_,_,h⟩
    obtain ⟨L,T,u,hT,hL,hl⟩ := h.more hf hK hn
    have := Finset.card_le_card hL
    exact ih (A.card - L.card) (by omega) hT hL rfl

theorem Presents.forest (p : Presents U V P A E) :
    ∃ Z w, Growing P V E A Z w := by
  obtain ⟨w,hw⟩ := p.solution
  have h : Growing P V E ∅ ∅ w := by
    refine ⟨⟨?_,?_⟩,Finset.empty_subset _,rfl,hw,?_⟩
    · simp
    · simp [Connected]
    simp
  exact h.finish p.toFrame (Finset.empty_subset _)

def extras (E Z : Finset (Edge G)) (w : ℕ → G) : Finset G :=
  (E \ Z).image (Edge.weight w)

theorem Growing.count (h : Growing P V E A Z w) :
    (extras E Z w).card + A.card ≤ E.card := by
  have he := Finset.card_sdiff_add_card_eq_card h.subset
  rw [h.card] at he
  have h₁ : (extras E Z w).card ≤ (E \ Z).card := Finset.card_image_le
  omega

theorem Growing.generates (h : Growing P V E A Z w) (p : Presents U V P A E) :
    Generates U V (extras E Z w) := by
  refine ⟨p.le,?_,?_⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact h.solution _ (Finset.mem_sdiff.mp he).1
  intro W hW hs
  apply p.force hW w
  intro e he
  by_cases hz : e ∈ Z
  · rw [h.trivialEdge e hz];exact W.one_mem
  exact hs (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨he,hz⟩))

theorem Presents.small (p : Presents U V P A E) :
    ∃ B : Finset G, Generates U V B ∧ B.card + A.card ≤ E.card := by
  obtain ⟨Z,w,h⟩ := p.forest
  exact ⟨_,h.generates p,h.count⟩

end Diagram

end Parafree.Coherence
