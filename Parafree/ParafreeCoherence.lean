module

public import Parafree.CoherentKernel
public import Parafree.FiniteExtensionFP
public import Parafree.ParafreeTheorem
import Lean.Elab.Tactic.Omega

/-!
# Coherence of finitely generated parafree groups
-/

@[expose] public section

namespace Parafree

universe u v w

variable {G : Type u} [Group G]


/-- Consequence C. -/
theorem IsParafree.coherent [Group.FG G] {r : ℕ} (h : IsParafree G r) :
    Coherent G := by
  rcases subsingleton_or_nontrivial G with hs|ht
  · let _ : Unique G := ⟨⟨1⟩,fun _ => hs.elim _ _⟩
    let _ : IsFreeGroup G :=
      IsFreeGroup.ofMulEquiv (MulEquiv.ofUnique : FreeGroup (Fin 0) ≃* G)
    exact coherent_free G
  obtain ⟨H,_,⟨a,ha⟩,χ,_,hf⟩ := h.free_kernel_cover Nat.prime_two
  let _ : H.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a Nat.prime_two.ne_zero)
  exact Coherence.of_finite_index (H := H) (Coherence.coherent χ
    (Almost.on_subgroup (h.residuallyP 2 Nat.prime_two) H.subtype_injective))

end Parafree
