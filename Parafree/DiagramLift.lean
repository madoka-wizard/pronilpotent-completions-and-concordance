module

public import Parafree.DiagramFiber
import Lean.Elab.Tactic.Omega

/-!
# Lifting letter transitions to a free group action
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

noncomputable def marker (U : Subgroup G) (f : G → D) (a : Node G) (d : D) : Space U D :=
  .inl (encode U f a d)

def Arrow (U : Subgroup G) (P : Finset G) (E : Finset (Edge G))
    (f : G → D) (η : Edge G → D) (l : Letter G) (x y : Sheet U D) : Prop :=
  ∃ e : Edge G, (e ∈ E ∨ e.internal P) ∧ e.tag = l ∧
    ∃ d : D, x = encode U f (e.pt false) d ∧ y = encode U f (e.pt true) (η e * d)

theorem Tight.pair (ht : Tight U P E) (he : e ∈ E ∨ e.internal P)
    (hb : b ∈ E ∨ b.internal P) (hl : e.tag = b.tag)
    (s : Bool) (hk : key U (e.pt s) = key U (b.pt s)) : e = b ∨ e.internal P ∧ b.internal P := by
  rcases he with he|he
  · exact Or.inl (ht.unique he hb s hl hk)
  rcases hb with hb|hb
  · exact Or.inl (ht.unique hb (Or.inr he) s hl.symm hk.symm).symm
  exact Or.inr ⟨he,hb⟩

theorem Tight.permutation (ht : Tight U P E) (hf : Law U f)
    (hi : ∀ e : Edge G, e.internal P → η e = 1) (l : Letter G) :
    ∃ r : Equiv.Perm (Space U D), ∀ e : Edge G, (e ∈ E ∨ e.internal P) → e.tag = l →
      ∀ d : D, r (marker U f (e.pt false) d) = marker U f (e.pt true) (η e * d) := by
  let R := Arrow U P E f η l
  have hr : ∀ {a b c}, R a b → R a c → b = c := by
    rintro a b c ⟨e,he,h₁,d,rfl,rfl⟩ ⟨i,hg,h₂,r,h,rfl⟩
    rcases ht.pair he hg (h₁.trans h₂.symm) false (enc_key h) with rfl|⟨he',hg'⟩
    · rw [encode_injective _ _ _ h]
    rw [hi _ he',hi _ hg',one_mul,one_mul]
    exact internal_equal hf he' hg' (h₁.trans h₂.symm) false h
  have hl : ∀ {a b c}, R a c → R b c → a = b := by
    rintro a b c ⟨e,he,h₁,d,rfl,rfl⟩ ⟨i,hg,h₂,r,rfl,h⟩
    rcases ht.pair he hg (h₁.trans h₂.symm) true (enc_key h) with rfl|⟨he',hg'⟩
    · rw [mul_left_cancel (encode_injective _ _ _ h)]
    rw [hi _ he',hi _ hg',one_mul,one_mul] at h
    exact internal_equal hf he' hg' (h₁.trans h₂.symm) true h
  obtain ⟨r,h⟩ := extend_partial R hr hl
  exact ⟨r,fun e he he' d => h ⟨e,he,he',d,rfl,rfl⟩⟩

def Matches (P : Finset G) (E : Finset (Edge G)) (f : G → D) (η : Edge G → D)
    (ρ : G →* Equiv.Perm (Space U D)) : Prop :=
  ∀ e : Edge G, (e ∈ E ∨ e.internal P) → ∀ d : D,
    ρ (IsFreeGroup.of e.tag) (marker U f (e.pt false) d) = marker U f (e.pt true) (η e * d)

theorem Tight.realize (ht : Tight U P E) (hf : Law U f)
    (hi : ∀ e : Edge G, e.internal P → η e = 1) :
    ∃ ρ : G →* Equiv.Perm (Space U D), Matches (U := U) P E f η ρ := by
  choose r hr using ht.permutation hf hi
  refine ⟨IsFreeGroup.lift r,?_⟩
  intro e he d
  rw [IsFreeGroup.lift_of]
  exact hr _ e he rfl d

end Diagram

end Parafree.Coherence
