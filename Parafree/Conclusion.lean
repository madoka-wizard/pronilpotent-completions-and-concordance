module

public import Parafree.ConsequenceB
public import Parafree.ConsequenceE
public import Parafree.MainReduction

/-!
# Statement of the theorem together with consequences A through E
-/

@[expose] public section

namespace Parafree

universe u

structure Consequences (G : Type u) [Group G] : Prop where
  A : IntegralHomologyVanishes G
  B : IntegralCohomologicalDimensionFormula G
  C : Coherent G
  D : LocallyHyperbolic G
  E_special : VirtuallyCompactSpecial G
  E_linear : IntegrallyLinear G

structure Conclusion (G : Type u) [Group G] : Prop extends Consequences G where
  cover : Nontrivial G → ∀ p : ℕ, p.Prime → HasFreeKernelCover G p

variable {G : Type u} [Group G] {r : ℕ}

theorem conclusion_free (G : Type u) [Group G] [Group.FG G] [IsFreeGroup G] :
    Conclusion G := by
  obtain ⟨hs,hl⟩ := consequenceE_free G
  exact ⟨⟨homology_free G, dimension_free G, coherent_free G, locallyHyperbolic_free G, hs, hl⟩,
    fun _ p _ => hasFreeKernelCover_of_free p⟩

theorem IsParafree.conclusion_of_rank_le_one [Group.FG G] (h : IsParafree G r) (hr : r ≤ 1) :
    Conclusion G := by
  let _ := h.free_small hr
  exact conclusion_free G

theorem IsParafree.consequences_of_covers [Group.FG G] [Nontrivial G]
    (h : IsParafree G r) (hr : 1 < r)
    (h₂ : HasFreeKernelCover G 2) (h₃ : HasFreeKernelCover G 3)
    (ht : AffineAlmostStability.{u,u} G 2) (hbs : NoBS G)
    (hm : MappingTorusCriterion.{u}) (hs : HyperbolicFreeByCyclicSpecial.{u}) :
    Consequences G := by
  have hd := h.hyperbolic_of_cover hr Nat.prime_two h₂ hbs hm
  have he := hd.special_of_cover Nat.prime_two h₂ hs
  exact ⟨h.homology_of_two_covers h₂ h₃, h.cd_of_two_covers h₂ h₃ ht,
    hd.coherent, hd, he, he.integrallyLinear⟩

theorem IsParafree.conclusion_of_covers [Group.FG G] (h : IsParafree G r)
    (hc : Nontrivial G → ∀ p : ℕ, p.Prime → HasFreeKernelCover G p)
    (ht : AffineAlmostStability.{u,u} G 2) (hbs : NoBS G)
    (hm : MappingTorusCriterion.{u}) (hs : HyperbolicFreeByCyclicSpecial.{u}) :
    Conclusion G := by
  rcases le_or_gt r 1 with hr | hr
  · exact h.conclusion_of_rank_le_one hr
  rcases subsingleton_or_nontrivial G with hG | hG
  · let _ : Unique G := ⟨⟨1⟩,fun _ => hG.elim _ _⟩
    let _ : IsFreeGroup G :=
      IsFreeGroup.ofMulEquiv (MulEquiv.ofUnique : FreeGroup (Fin 0) ≃* G)
    exact conclusion_free G
  exact ⟨h.consequences_of_covers hr (hc hG 2 Nat.prime_two) (hc hG 3 Nat.prime_three)
    ht hbs hm hs, hc⟩

end Parafree
