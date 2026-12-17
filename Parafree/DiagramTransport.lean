module

public import Parafree.DiagramLift
import Lean.Elab.Tactic.Omega

/-!
# Transport to the base fiber along the forest
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable [IsFreeGroup G] {U V W : Subgroup G} {P : Finset G} {n : ℕ}

namespace Diagram

variable {A : Finset ℕ} {E : Finset (Edge G)} {e b : Edge G} {w : ℕ → G}


open scoped Classical

open Dehn.Extension

variable {D : Type v} [Group D] {f z : G → D} {a c : Node G} {d r : D}

variable {η : Edge G → D} {ρ : G →* Equiv.Perm (Space U D)}

def Joined (P : Finset G) : Prop :=
  ∀ C : Node G → Prop, C (.inl 1) → (∀ e : Edge G, e.internal P →
    (C (e.pt true) ↔ C (e.pt false))) → ∀ x ∈ P, C (.inl x)

structure Pins (U : Subgroup G) (P : Finset G) : Prop where
  one : 1 ∈ P
  joined : Joined P
  spans : ∀ L : Subgroup G, (∀ p ∈ P, ∀ q ∈ P, p*q⁻¹ ∈ U → p*q⁻¹ ∈ L) → U ≤ L

def Return (f : G → D) (ρ : G →* Equiv.Perm (Space U D)) (w : ℕ → G) (a : Node G) : Prop :=
  ∀ d : D, ρ (pos w a) (marker U f a d) = marker U f (.inl 1) d

theorem Matches.step (h : Matches (U := U) P E f η ρ)
    (he : e ∈ E ∨ e.internal P)
    (hw : Edge.weight w e = 1) (hi : η e = 1) :
    Return (U := U) f ρ w (e.pt true) ↔ Return (U := U) f ρ w (e.pt false) := by
  have heq : pos w (e.pt true) * IsFreeGroup.of e.tag = pos w (e.pt false) :=
    mul_inv_eq_one.mp hw
  unfold Return
  have he' (d : D) : ρ (pos w (e.pt false)) (marker U f (e.pt false) d) =
      ρ (pos w (e.pt true)) (marker U f (e.pt true) d) := by
    rw [← heq,map_mul,Equiv.Perm.mul_apply,h e he d,hi,one_mul]
  simp only [he']

variable {Z : Finset (Edge G)}

theorem Matches.return_all (h : Matches (U := U) P E f η ρ)
    (hp : Joined P) (hg : Growing P V E A Z w)
    (hi : ∀ e : Edge G, e.internal P → η e = 1)
    (hz : ∀ e ∈ Z, η e = 1) (ha : ok P A a) :
    Return (U := U) f ρ w a := by
  let C := Return (U := U) f ρ w
  have hone : C (.inl 1) := by
    intro d
    rw [pos,map_one];rfl
  have hp' := hp C hone (fun e he => h.step (Or.inr he) (he.value w) (hi e he))
  cases a with
  | inl p => exact hp' p ha
  | inr j =>
    have hC : ∀ p, ok P A (.inl p) → C (.inl p) := hp'
    apply hg.linked (fun v => ok P A v → C v) hC _ j ha ha
    intro e he
    have hst := h.step (Or.inl (hg.subset he)) (hg.trivialEdge _ he) (hz _ he)
    exact ⟨fun h _ => hst.mp (h (hg.ends _ he true)),
      fun h _ => hst.mpr (h (hg.ends _ he false))⟩

omit [IsFreeGroup G] in
theorem Return.back (h : Return (U := U) f ρ w a) (d : D) :
    ρ (pos w a)⁻¹ (marker U f (.inl 1) d) = marker U f a d := by
  rw [map_inv,← h d]
  exact (ρ (pos w a)).symm_apply_apply _

theorem Matches.read (h : Matches (U := U) P E f η ρ) (he : e ∈ E)
    (hs : Return (U := U) f ρ w (e.pt true)) (ht : Return (U := U) f ρ w (e.pt false)) :
    Carries ρ (marker U f (.inl 1)) (Edge.weight w e) (η e) := by
  intro d
  rw [Edge.weight,map_mul,map_mul,Equiv.Perm.mul_apply,ht.back,Equiv.Perm.mul_apply,
    h e (Or.inl he) d,hs]

theorem pin_return (hf : Law U f) {p q : G}
    (hp : Return (U := U) f ρ w (.inl p)) (hq : Return (U := U) f ρ w (.inl q))
    (h : p*q⁻¹ ∈ U) :
    Carries ρ (marker U f (.inl 1)) (p*q⁻¹) (f (p*q⁻¹)) := by
  intro d
  have he : marker U f (.inl p) (f (p*q⁻¹) * d) = marker U f (.inl q) d :=
    congrArg Sum.inl (encode_change hf h d)
  have he' := hq.back d
  rw [pos] at he'
  rw [map_mul,Equiv.Perm.mul_apply,he',← he]
  exact hp _

end Diagram

end Parafree.Coherence
