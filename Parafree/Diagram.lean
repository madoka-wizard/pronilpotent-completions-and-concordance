module

public import Parafree.RelativeReduction
import Lean.Elab.Tactic.Omega

/-!
# Finite labelled diagrams for generation over a subgroup
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable [IsFreeGroup G] {U V W : Subgroup G} {P : Finset G} {n : ℕ}

namespace Diagram

abbrev Node (G : Type u) := G ⊕ ℕ
abbrev Letter (G : Type u) [Group G] [IsFreeGroup G] := IsFreeGroup.Generators G

def ok (P : Finset G) (A : Finset ℕ) : Node G → Prop
  | .inl a => a ∈ P
  | .inr j => j ∈ A

def pos (w : ℕ → G) : Node G → G
  | .inl a => a
  | .inr j => w j

def key (U : Subgroup G) : Node G → (G ⧸ U) ⊕ ℕ
  | .inl a => .inl (QuotientGroup.mk a⁻¹)
  | .inr j => .inr j

omit [IsFreeGroup G] in
theorem key_eq {x y : G} : key U (.inl x) = key U (.inl y) ↔ x*y⁻¹ ∈ U := by
  rw [key,key,Sum.inl.injEq,QuotientGroup.eq,inv_inv]

omit [IsFreeGroup G] in
theorem key_pos {a b : Node G} (w : ℕ → G) (h : key U a = key U b) :
    pos w a * (pos w b)⁻¹ ∈ U := by
  cases a <;> cases b
  · exact key_eq.mp h
  · cases h
  · cases h
  · have hh := Sum.inr.inj h
    rw [hh,mul_inv_cancel];exact U.one_mem

omit [IsFreeGroup G] in
theorem key_up {a b : Node G} (h : key U a = key U b) (hu : U ≤ W) : key W a = key W b := by
  cases a <;> cases b
  · exact key_eq.mpr (hu (key_eq.mp h))
  · cases h
  · cases h
  have hh := Sum.inr.inj h
  rw [hh]

structure Edge (G : Type u) [Group G] [IsFreeGroup G] where
  pt : Bool → Node G
  tag : Letter G

namespace Edge

def symbol (e : Edge G) (s : Bool) : G :=
  if s then IsFreeGroup.of e.tag else (IsFreeGroup.of e.tag)⁻¹

def weight (w : ℕ → G) (e : Edge G) : G :=
  pos w (e.pt true) * IsFreeGroup.of e.tag * (pos w (e.pt false))⁻¹

def read (w : ℕ → G) (e : Edge G) (s : Bool) : G :=
  pos w (e.pt s) * e.symbol s * (pos w (e.pt (!s)))⁻¹

theorem read_true (w : ℕ → G) (e : Edge G) : read w e true = weight w e := rfl

theorem read_false (w : ℕ → G) (e : Edge G) : read w e false = (weight w e)⁻¹ := by
  simp [weight,read,symbol,mul_assoc]

theorem read_mem (w : ℕ → G) (e : Edge G) (s : Bool) :
    read w e s ∈ U ↔ weight w e ∈ U := by
  cases s <;> simp only [read_true,read_false,U.inv_mem_iff]

theorem read_one (w : ℕ → G) (e : Edge G) (s : Bool) :
    read w e s = 1 ↔ weight w e = 1 := by
  cases s <;> simp only [read_true,read_false,inv_eq_one]

def map (f : Node G → Node G) (e : Edge G) : Edge G := ⟨f ∘ e.pt,e.tag⟩

def internal (P : Finset G) (e : Edge G) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, e.pt true = .inl a ∧ e.pt false = .inl b ∧ a * IsFreeGroup.of e.tag = b

theorem internal.value {e : Edge G} (h : internal P e) (w : ℕ → G) :
    weight w e = 1 := by
  obtain ⟨a,_,b,_,h₁,h₂,he⟩ := h
  rw [weight,h₁,h₂,pos,pos,he,mul_inv_cancel]

theorem internal.endpoints {e : Edge G} (h : internal P e) (s : Bool) :
    ∃ a ∈ P, e.pt s = .inl a := by
  obtain ⟨a,ha,b,hb,h₁,h₂,_⟩ := h
  cases s
  · exact ⟨_,hb,h₂⟩
  exact ⟨_,ha,h₁⟩

end Edge

variable {A : Finset ℕ} {E : Finset (Edge G)} {e b : Edge G} {w : ℕ → G}

def Connected (A : Finset ℕ) (E : Finset (Edge G)) : Prop :=
  ∀ C : Node G → Prop, (∀ a, C (.inl a)) → (∀ e ∈ E, C (e.pt true) ↔ C (e.pt false)) →
    ∀ j ∈ A, C (.inr j)

def InGroup (V : Subgroup G) (E : Finset (Edge G)) (w : ℕ → G) : Prop :=
  ∀ e ∈ E, Edge.weight w e ∈ V

structure Frame (P : Finset G) (A : Finset ℕ) (E : Finset (Edge G)) : Prop where
  ends : ∀ e ∈ E, ∀ s, ok P A (e.pt s)
  linked : Connected A E

structure Presents (U V : Subgroup G) (P : Finset G) (A : Finset ℕ)
    (E : Finset (Edge G)) : Prop extends Frame P A E where
  le : U ≤ V
  solution : ∃ w, InGroup V E w
  force : ∀ {W : Subgroup G}, U ≤ W → ∀ w, InGroup W E w → V ≤ W

theorem connected_iff {C : Node G → Prop} (h : C (e.pt true) ↔ C (e.pt false)) (s : Bool) :
    C (e.pt s) ↔ C (e.pt (!s)) := by
  cases s
  · exact h.symm
  exact h

end Diagram

end Parafree.Coherence
