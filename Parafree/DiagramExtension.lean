module

public import Parafree.Diagram
import Lean.Elab.Tactic.Omega

/-!
# Attaching one letter and changing auxiliary positions
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable [IsFreeGroup G] {U V W : Subgroup G} {P : Finset G} {n : ℕ}

namespace Diagram

variable {A : Finset ℕ} {E : Finset (Edge G)} {e b : Edge G} {w : ℕ → G}


open scoped Classical

variable {a b' : Node G} {B : Finset ℕ}

omit [Group G] [IsFreeGroup G] in
theorem ok.mono (h : ok P A a) (hle : A ⊆ B) : ok P B a := by
  cases a
  · exact h
  exact hle h

omit [Group G] [IsFreeGroup G] in
theorem ok.pos_congr (h : ok P A a) {w' : ℕ → G} (he : ∀ j ∈ A, w' j = w j) :
    pos w' a = pos w a := by
  cases a with
  | inl => rfl
  | inr j => exact he j h

theorem InGroup.congr (h : InGroup V E w) (hf : Frame P A E) {w' : ℕ → G}
    (he : ∀ j ∈ A, w' j = w j) : InGroup V E w' := by
  intro e hmem
  rw [Edge.weight,(hf.ends _ hmem _).pos_congr he,(hf.ends _ hmem _).pos_congr he]
  exact h _ hmem

theorem letter_edge (a b : Node G) (l : Letter G × Bool) :
    ∃ e : Edge G, e.pt l.2 = a ∧ e.pt (!l.2) = b ∧
      e.symbol l.2 = IsFreeGroup.mulEquiv G (Dehn.letter l) := by
  rcases l with ⟨i,_ | _⟩
  · refine ⟨⟨fun s => if s then b else a,i⟩,rfl,rfl,?_⟩
    change (IsFreeGroup.of i)⁻¹ = IsFreeGroup.mulEquiv G ((FreeGroup.of i)⁻¹)
    rw [map_inv];rfl
  exact ⟨⟨fun s => if s then a else b,i⟩,rfl,rfl,rfl⟩

theorem Frame.add_edge (hf : Frame P A E) (hle : A ⊆ B)
    {s : Bool} (ha : ok P A (e.pt s)) (hb : ok P B (e.pt (!s)))
    (hnew : ∀ j ∈ B, j ∉ A → e.pt (!s) = .inr j) : Frame P B (insert e E) where
  ends := by
    intro f h t
    rcases Finset.mem_insert.mp h with rfl|h
    · have h' := ha.mono hle
      rcases show t = s ∨ t = (!s) by cases t <;> cases s <;> simp with rfl|rfl
      · exact h'
      exact hb
    exact (hf.ends f h t).mono hle
  linked := by
    intro C hc he
    have old := hf.linked C hc (fun f h => he f (Finset.mem_insert_of_mem h))
    intro j hj
    by_cases h : j ∈ A
    · exact old j h
    rw [← hnew j hj h]
    apply (connected_iff (he e (Finset.mem_insert_self _ _)) s).mp
    generalize e.pt s = v at ha ⊢
    cases v
    · exact hc _
    exact old _ ha

theorem insert_equiv (s : Bool) :
    InGroup V (insert e E) w ↔ InGroup V E w ∧ Edge.read w e s ∈ V := by
  rw [Edge.read_mem]
  constructor
  · exact fun h => ⟨fun f hf => h f (Finset.mem_insert_of_mem hf),h e (Finset.mem_insert_self _ _)⟩
  rintro ⟨h,h'⟩ f hf
  rcases Finset.mem_insert.mp hf with rfl|hf
  · exact h'
  exact h _ hf

def HasPath (P : Finset G) (A : Finset ℕ) (E : Finset (Edge G))
    (V : Subgroup G) (a b : Node G) (x : G) : Prop :=
  ∃ (B : Finset ℕ) (F : Finset (Edge G)), Frame P B F ∧
    F.card + A.card ≤ E.card + B.card + 1 ∧ (∃ w, InGroup V F w) ∧
    ∀ (W : Subgroup G) (w : ℕ → G), InGroup W F w →
      InGroup W E w ∧ pos w a * x * (pos w b)⁻¹ ∈ W

theorem Frame.single (hf : Frame P A E) (ha : ok P A a) (hb : ok P A b')
    (hw : InGroup V E w) (l : Letter G × Bool)
    (hx : pos w a * IsFreeGroup.mulEquiv G (Dehn.letter l) * (pos w b')⁻¹ ∈ V) :
    HasPath P A E V a b' (IsFreeGroup.mulEquiv G (Dehn.letter l)) := by
  obtain ⟨e,he,hb',hs⟩ := letter_edge a b' l
  refine ⟨A,insert e E,hf.add_edge (Finset.Subset.refl _)
    (s := l.2) (he.symm ▸ ha) (hb'.symm ▸ hb) (fun _ h h' => (h' h).elim),?_,⟨w,?_⟩,?_⟩
  · have := Finset.card_insert_le e E
    omega
  · rw [insert_equiv l.2,Edge.read,he,hb',hs]
    exact ⟨hw,hx⟩
  intro W w' h
  rwa [insert_equiv l.2,Edge.read,he,hb',hs] at h

end Diagram

end Parafree.Coherence
