module

public import Parafree.HmlRegularBasis
import Lean.Elab.Tactic.Omega

/-!
# Finite p-covers of the integral pronilpotent completion
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology

open Family Surface Cosets
open scoped MonoidAlgebra

/-- Section 5. The action is conjugation by action_conj. The maps descend and
transfer are induced by subgroup inclusion and the norm, respectively. -/
theorem finite_cover {α : Type} [Finite α] [Nontrivial α]
    (U : Subgroup (P α)) [U.Normal] [Finite (P α ⧸ U)]
    {p : ℕ} [Fact p.Prime] (hp : IsPGroup p (P α ⧸ U)) (e : ℕ) (he : 1 ≤ e) :
    let R := ZMod (p^e)
    let Q := P α ⧸ U
    (∀ g : P α, ∀ x : second R U, action R U (projQ U g) x = conjugation R U g x) ∧
    Nonempty (Module.Basis Bits R[Q] (action R U).asModule) ∧
    Function.Bijective (descend R U) ∧
    Function.Injective (transfer R U) ∧ LinearMap.range (transfer R U) = (action R U).invariants := by
  obtain ⟨c⟩ := has_model U hp e he
  exact ⟨action_conj _ _,⟨Cosets.basis c⟩,bijective_descend c,injective_transfer c,range_transfer c⟩

end Parafree.Pro.Homology
