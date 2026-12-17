module

public import Parafree.Derivation

/-!
# Reduction of the covering theorem to the remaining inputs of §§1–2

The same scalar map is used in the localization and expansion hypotheses.
Only the restriction of the derivation to its finite-dimensional span is
passed to the expansion argument.
-/

@[expose] public section

namespace Parafree

universe u v w z b c

variable {G : Type u} [Group G] {p r : ℕ} {D : Type v} [DivisionRing D]

def ExpandsAtLevel (ρ : GroupRing G p →+* D) : Prop :=
  IsRFRSChain (pSeries G p) →
    ∀ (Y : Type w) [AddCommGroup Y] [Module D Y] [Module.Finite D Y]
      (δ : SeparatingDerivation G D Y), δ.act = ρ.toMonoidHom.comp (regular G p) →
        Nonempty (LevelExpansion.{u,z,b,v,w,c} δ p)

theorem IsParafree.hasFreeKernelCover_of_localization
    [Group.FG G] [Nontrivial G] (h : IsParafree G r) (hp : p.Prime)
    (hcy : CyclicCentralizers G) (hres : ∀ q : ℕ, q.Prime → ResiduallyP G q)
    {ρ : GroupRing G p →+* D} (hloc : LocalizesAbelian.{u,v,w} ρ)
    (hexp : ExpandsAtLevel.{u,v,max u w,z,b,c} ρ)
    (htree : ∀ (i : ℕ) (χ : pSeries G p i →* Multiplicative ℤ),
      Function.Surjective χ → AffineAlmostStability.{u,c} χ.ker p) :
    HasFreeKernelCover G p := by
  obtain ⟨Y, hY, hD, δ, hδ⟩ := separating_of_localization hp hcy hloc
  let _ := δ.finite_span
  obtain ⟨L⟩ := hexp ((h.isRFRSChain_iff hp).mpr (hres p hp)) δ.span δ.restrictSpan hδ
  exact h.hasFreeKernelCover_of_level hp hcy
    (noFiniteSubgroups_of_residually_all_primes hres) L
    (htree L.i L.χ L.onto _ L.data.cocycle)

end Parafree
