module

public import Parafree.Conclusion

/-!
# Exact remaining hypotheses for the general rank case

The hypotheses concern the ground group, localization, expansions,
affine almost stability and the two geometric criteria. The homological
and linear representation arguments need no other inputs.
-/

@[expose] public section

namespace Parafree

universe u

def AffineTreeTheorem : Prop :=
  ∀ (K : Type u) [Group K] (p : ℕ), p.Prime → AffineAlmostStability.{u,u} K p

def HasLocalExpansions (G : Type u) [Group G] : Prop :=
  ∀ p : ℕ, p.Prime →
    ∃ (D : Type u) (_ : DivisionRing D) (ρ : GroupRing G p →+* D),
      LocalizesAbelian.{u,u,u} ρ ∧ ExpandsAtLevel.{u,u,u,u,u,u} ρ

theorem IsParafree.conclusion_of_localization {G : Type u} [Group G] [Group.FG G]
    {r : ℕ} (h : IsParafree G r)
    (hcy : CyclicCentralizers G) (hres : ∀ p : ℕ, p.Prime → ResiduallyP G p)
    (hl : HasLocalExpansions G) (ht : AffineTreeTheorem.{u})
    (hm : MappingTorusCriterion.{u}) (hs : HyperbolicFreeByCyclicSpecial.{u}) :
    Conclusion G := by
  refine h.conclusion_of_covers ?_ (ht G 2 Nat.prime_two)
    (noBS_of_centralizers_residual hcy hres) hm hs
  intro hG p hp
  obtain ⟨D,hD,ρ,hloc,hexp⟩ := hl p hp
  exact h.hasFreeKernelCover_of_localization hp hcy hres hloc hexp
    (fun _ _ _ => ht _ p hp)

end Parafree
