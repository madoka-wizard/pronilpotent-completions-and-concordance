module

public import Parafree.FiberAction
import Lean.Elab.Tactic.Omega

/-!
# Extending a partial injection to a permutation on two copies
-/

@[expose] public section

namespace Parafree.Coherence

universe u


open scoped Classical

variable {X : Type u}

theorem extend_partial (R : X → X → Prop)
    (fr : ∀ {a b c}, R a b → R a c → b = c)
    (fl : ∀ {a b c}, R a c → R b c → a = b) :
    ∃ r : Equiv.Perm (X ⊕ X), ∀ {x y}, R x y → r (.inl x) = .inl y := by
  let L (a : X) : X ⊕ X := if h : ∃ b, R a b then .inr h.choose else .inl a
  let B (b : X) : X ⊕ X := if h : ∃ a, R a b then .inl h.choose else .inr b
  let σ : X ⊕ X → X ⊕ X := Sum.elim L B
  have ha {a b} (h : R a b) : σ (.inl a) = .inr b := by
    have hex : ∃ c, R a c := ⟨b,h⟩
    change L a = _
    rw [show L a = .inr hex.choose from dif_pos hex,fr hex.choose_spec h]
  have hb {a b} (h : R a b) : σ (.inr b) = .inl a := by
    have hex : ∃ c, R c b := ⟨a,h⟩
    change B b = _
    rw [show B b = .inl hex.choose from dif_pos hex,fl hex.choose_spec h]
  have hi : Function.Involutive σ := by
    rintro (a|b)
    · by_cases h : ∃ b, R a b
      · rw [ha h.choose_spec,hb h.choose_spec]
      have he : σ (.inl a) = .inl a := dif_neg h
      rw [he,he]
    by_cases h : ∃ a, R a b
    · rw [hb h.choose_spec,ha h.choose_spec]
    have he : σ (.inr b) = .inr b := dif_neg h
    rw [he,he]
  let e : Equiv.Perm (X ⊕ X) := ⟨σ,σ,hi,hi⟩
  refine ⟨e.trans (Equiv.sumComm X X),?_⟩
  intro x y h
  change Sum.swap (σ (.inl x)) = _
  rw [ha h];rfl

end Parafree.Coherence
