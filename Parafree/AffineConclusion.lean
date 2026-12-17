module

public import Parafree.AffineApplications
import Lean.Elab.Tactic.Omega

/-!
# The reduction after the integral Magnus and affine freeness arguments
-/

@[expose] public section

namespace Parafree

universe u

variable {G : Type u} [Group G] [Group.FG G] {r : ℕ}


theorem IsParafree.conclusion_of_all_covers (h : IsParafree G r)
    (hc : Nontrivial G → ∀ p : ℕ, p.Prime → HasFreeKernelCover G p)
    (hm : MappingTorusCriterion.{u}) (hs : HyperbolicFreeByCyclicSpecial.{u}) :
    Conclusion G := by
  rcases le_or_gt r 1 with hr | hr
  · exact h.conclusion_of_rank_le_one hr
  rcases subsingleton_or_nontrivial G with hG | hG
  · let _ : Unique G := ⟨⟨1⟩,fun _ => hG.elim _ _⟩
    let _ : IsFreeGroup G :=
      IsFreeGroup.ofMulEquiv (MulEquiv.ofUnique : FreeGroup (Fin 0) ≃* G)
    exact conclusion_free G
  have h₂ := hc hG 2 Nat.prime_two
  have h₃ := hc hG 3 Nat.prime_three
  have hd := h.hyperbolic_of_cover hr Nat.prime_two h₂ h.noBS hm
  have he := hd.special_of_cover Nat.prime_two h₂ hs
  exact ⟨⟨h.homology_of_two_covers h₂ h₃,h.cd_of_covers h₂ h₃,
    hd.coherent,hd,he,he.integrallyLinear⟩,hc⟩

theorem IsParafree.conclusion_of_local_expansions (h : IsParafree G r)
    (hl : HasLocalExpansions G)
    (hm : MappingTorusCriterion.{u}) (hs : HyperbolicFreeByCyclicSpecial.{u}) :
    Conclusion G :=
  h.conclusion_of_all_covers (fun _ => h.cover_of_local_expansions hl) hm hs

end Parafree
