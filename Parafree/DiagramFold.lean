module

public import Parafree.DiagramOverlap
import Lean.Elab.Tactic.Omega

/-!
# Preservation of the subgroup when folding a pair of edges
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

variable {s : Bool} {B : Finset ℕ} {f : Node G → Node G}

def induced (f : Node G → Node G) (w : ℕ → G) (j : ℕ) := pos w (f (.inr j))

omit [Group G] [IsFreeGroup G] in
theorem pos_induced (hp : ∀ a, f (.inl a) = .inl a) (a : Node G) :
    pos (induced f w) a = pos w (f a) := by
  cases a
  · rw [hp];rfl
  rfl

theorem map_weight (hp : ∀ a, f (.inl a) = .inl a) (e : Edge G) :
    Edge.weight w (Edge.map f e) = Edge.weight (induced f w) e := by
  simp only [Edge.weight,Edge.map,Function.comp_apply,pos_induced hp]

def folded (E : Finset (Edge G)) (e : Edge G) (f : Node G → Node G) : Finset (Edge G) :=
  (E.erase e).image (Edge.map f)

theorem folded_card (he : e ∈ E) : (folded E e f).card < E.card :=
  lt_of_le_of_lt Finset.card_image_le (Finset.card_erase_lt_of_mem he)

theorem Conflict.fold (h : Conflict U P E e b s) (p : Presents U V P A E)
    (hu : U ≤ W) (hv : W ≤ V)
    (hp : ∀ a, f (.inl a) = .inl a)
    (hok : ∀ v, ok P A v → ok P B (f v))
    (hfix : ∀ j ∈ B, j ∈ A ∧ f (.inr j) = .inr j)
    (he : key W (f (e.pt (!s))) = key W (f (b.pt (!s))))
    (hd : ∀ w, InGroup V E w → ∀ j, pos w (f (.inr j)) * (w j)⁻¹ ∈ V) :
    Presents W V P B (folded E e f) := by
  refine ⟨⟨?_,?_⟩,hv,?_,?_⟩
  · intro i hi t
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact hok _ (p.ends k (Finset.mem_of_mem_erase hk) t)
  · intro C hc hc' j hj
    have hc₀ : ∀ a, (C ∘ f) (.inl a) := fun a => by simp only [Function.comp_apply,hp,hc]
    have hc₁ : ∀ i ∈ E.erase e, (C ∘ f) (i.pt true) ↔ (C ∘ f) (i.pt false) :=
      fun i hi => hc' _ (Finset.mem_image_of_mem _ hi)
    obtain ⟨h₁,h₂⟩ := hfix j hj
    rw [← h₂]
    exact p.linked (C ∘ f) hc₀ (h.restore_conn _ hc₀ hc₁ (key_same (C := C) he hc)) j h₁
  · obtain ⟨w,hw⟩ := p.solution
    have hadj : InGroup V E (induced f w) := hw.adjust (hd w hw)
    refine ⟨w,?_⟩
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    rw [map_weight hp]
    exact hadj _ (Finset.mem_of_mem_erase hk)
  intro L hl w hw
  apply p.force (hu.trans hl) (induced f w)
  apply h.restore (hu.trans hl)
  · intro k hk
    rw [← map_weight hp]
    exact hw _ (Finset.mem_image_of_mem _ hk)
  rw [pos_induced hp,pos_induced hp]
  exact hl (key_pos w he)

theorem Conflict.drop (h : Conflict U P E e b s) (p : Presents U V P A E)
    (hu : U ≤ W) (hv : W ≤ V) (he : key W (e.pt (!s)) = key W (b.pt (!s))) :
    Presents W V P A (folded E e id) :=
  h.fold p hu hv (fun _ => rfl) (fun _ h => h) (fun _ h => ⟨h,rfl⟩) he
    (fun w _ j => by change w j * (w j)⁻¹ ∈ V;rw [mul_inv_cancel];exact V.one_mem)

end Diagram

end Parafree.Coherence
