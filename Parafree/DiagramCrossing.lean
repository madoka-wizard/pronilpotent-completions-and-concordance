module

public import Parafree.DiagramExtension
import Lean.Elab.Tactic.Omega

/-!
# Extending a partial spanning forest by one edge
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable [IsFreeGroup G] {U V W : Subgroup G} {P : Finset G} {n : ℕ}

namespace Diagram

variable {A : Finset ℕ} {E : Finset (Edge G)} {e b : Edge G} {w : ℕ → G}


open scoped Classical

omit [IsFreeGroup G] in
theorem replace_ends {a b c d x : G} (h : a * x * b⁻¹ ∈ U)
    (h₁ : c * a⁻¹ ∈ U) (h₂ : d * b⁻¹ ∈ U) : c * x * d⁻¹ ∈ U := by
  simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using
    U.mul_mem h₁ (U.mul_mem h (U.inv_mem h₂))

theorem InGroup.adjust (h : InGroup V E w) {w' : ℕ → G}
    (hd : ∀ i, w' i * (w i)⁻¹ ∈ V) : InGroup V E w' := by
  have he (v : Node G) : pos w' v * (pos w v)⁻¹ ∈ V := by
    cases v
    · rw [pos,pos,mul_inv_cancel];exact V.one_mem
    exact hd _
  exact fun e hmem => replace_ends (h e hmem) (he _) (he _)

variable {K : Finset ℕ} {Z : Finset (Edge G)}

def fixed (K : Finset ℕ) : Node G → Prop
  | .inl _ => True
  | .inr j => j ∈ K

omit [Group G] [IsFreeGroup G] in
theorem ok.fixed_mem {v : Node G} (h : ok P K v) : fixed K v := by
  cases v
  · trivial
  exact h

theorem Frame.crossing (hf : Frame P A E) (hk : ¬ A ⊆ K) :
    ∃ e ∈ E, ∃ s : Bool, ok P K (e.pt s) ∧
      ∃ j ∈ A, j ∉ K ∧ e.pt (!s) = .inr j := by
  by_contra hn
  have step (e : Edge G) (he : e ∈ E) (s : Bool) (hs : fixed K (e.pt s)) :
      fixed K (e.pt (!s)) := by
    have ha := hf.ends e he s
    have hb := hf.ends e he (!s)
    have h₁ : ok P K (e.pt s) := by
      generalize e.pt s = v at ha hs ⊢
      cases v
      · exact ha
      exact hs
    cases ht : e.pt (!s) with
    | inl => trivial
    | inr j =>
      rw [ht] at hb
      exact Classical.byContradiction fun hj => hn ⟨e,he,s,h₁,j,hb,hj,ht⟩
  apply hk
  intro j hj
  exact hf.linked (fixed K) (fun _ => trivial)
    (fun e he => ⟨step e he true,step e he false⟩) j hj

structure Growing (P : Finset G) (V : Subgroup G) (E : Finset (Edge G))
    (K : Finset ℕ) (Z : Finset (Edge G)) (w : ℕ → G) : Prop extends Frame P K Z where
  subset : Z ⊆ E
  card : Z.card = K.card
  solution : InGroup V E w
  trivialEdge : ∀ e ∈ Z, Edge.weight w e = 1

theorem Growing.more (h : Growing P V E K Z w) (hf : Frame P A E)
    (hK : K ⊆ A) (hn : ¬ A ⊆ K) :
    ∃ (L : Finset ℕ) (T : Finset (Edge G)) (u : ℕ → G), Growing P V E L T u ∧ L ⊆ A ∧
      K.card < L.card := by
  obtain ⟨e,he,s,hs,j,hj,hjk,ht⟩ := hf.crossing hn
  have hne : e ∉ Z := by
    intro hz
    have := h.ends e hz (!s)
    rw [ht] at this
    exact hjk this
  let u := Function.update w j (pos w (e.pt s) * e.symbol s)
  have heq : ∀ k ∈ K, u k = w k :=
    fun k hk => Function.update_of_ne (show k ≠ j by rintro rfl;exact hjk hk) _ _
  have hu : u j = pos w (e.pt s) * e.symbol s := Function.update_self ..
  have hnew : Frame P (insert j K) (insert e Z) := by
    refine h.toFrame.add_edge (Finset.subset_insert _ _) hs ?_ ?_
    · rw [ht];exact Finset.mem_insert_self _ _
    intro k hk hk'
    rw [(Finset.mem_insert.mp hk).resolve_right hk']
    exact ht
  refine ⟨insert j K,insert e Z,u,
    ⟨hnew,Finset.insert_subset he h.subset,?_,?_,?_⟩,Finset.insert_subset hj hK,?_⟩
  · rw [Finset.card_insert_of_notMem hjk,Finset.card_insert_of_notMem hne,h.card]
  · apply h.solution.adjust
    intro k
    by_cases hkj : k = j
    · subst k
      have hh := (Edge.read_mem w e s).mpr (h.solution e he)
      rw [Edge.read,ht,pos] at hh
      rw [hu];exact hh
    rw [show u k = w k from Function.update_of_ne hkj _ _,mul_inv_cancel]
    exact V.one_mem
  · intro f hmem
    rcases Finset.mem_insert.mp hmem with rfl|hm
    · rw [← Edge.read_one u f s,Edge.read,ht,hs.pos_congr heq,pos,hu,mul_inv_cancel]
    rw [Edge.weight,(h.ends _ hm _).pos_congr heq,(h.ends _ hm _).pos_congr heq]
    exact h.trivialEdge _ hm
  rw [Finset.card_insert_of_notMem hjk]
  omega

end Diagram

end Parafree.Coherence
