module

public import Parafree.HmlTheoremA
public import Parafree.HmlTheoremB
public import Parafree.HmlCorollaryCOne
public import Parafree.HmlTheoremD
public import Parafree.HmlHatProposition
public import Parafree.HmlFibreRemark
public import Parafree.HmlVogelCorollary
public import Parafree.HmlRibbonSplitting
public import Parafree.HmlSurgeryToSlice
public import Parafree.HmlCompactTheoremF
public import Parafree.HmlStandardTheoremF
public import Parafree.LowerCentralLength
public import Parafree.LinkApplications
import Batteries.Tactic.Alias

/-!
# Pronilpotent completions of groups and concordance theory

Paper by Vasily Ionin, Sergei O. Ivanov, Artem Kuzminskiy, Roman Mikhailov.

See docs/proof-map.md for the models used here and the remaining geometric steps.
-/

@[expose] public section
noncomputable section

namespace Parafree.Paper

open CategoryTheory CategoryTheory.Limits Pro Pro.Homology
open scoped commutatorElement

/-- A (th:global). Sequences of basis letters index the direct sum. -/
theorem theoremA (α : Type) [Nontrivial α] :
    IsLeast {d : ℕ | HasProjectiveDimensionLT (Surface.trivial ℤ (P α)) (d+1)} 2 ∧
    IsLeast (dimensionBounds ℤ (P α)) 2 ∧
    Nonempty (Surface.second ℤ (P α) ≃ₗ[ℤ] ((ℕ → α) →₀ ℤ)) ∧
    ∀ B : Subgroup (P α), Module.Free ℤ (Surface.second ℤ B) ∧
      ∀ M : Rep.{0} ℤ B, ∀ n : ℕ, 3 ≤ n → IsZero (groupHomology M n) :=
  Revised.theoremA α

/-- A.1 (co:orr), weak equivalence on Kan loop groups. -/
alias corollaryA1 := Revised.corollaryA1

universe u

/-- B (th:local). The embedding is arbitrary and the cover may depend on the prime. -/
theorem theoremB {α G : Type u} [Group G] [Group.FG G] {e : G →* P α}
    (he : Function.Injective e) :
    (Nontrivial G → ∀ p : ℕ, p.Prime → HasFreeKernelCover G p) ∧
    WordHyperbolic G ∧ LocallyQuasiconvex G ∧ VirtuallyCompactSpecial G ∧
    Group.IsFinitelyPresented G ∧ Classifying.FiniteModel G ∧
    HasProjectiveDimensionLT (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) 3 ∧
    ∃ N : ℕ, 0 < N ∧ ∃ f : G →* Matrix.GeneralLinearGroup (Fin N) ℤ, Function.Injective f :=
  Pro.theoremB he

/-- B.1 (co:geometry), including Howson's property at arbitrary rank. -/
alias corollaryB1 := Pro.FreeQuotients.corollaryB1

/-- B.2 (co:parafree), for an arbitrary basis and a finitely generated group. -/
alias corollaryB2 := Pro.FreeQuotients.corollaryB2

/-- C (th:pro). Representations encode abstract actions, with no continuity field. -/
theorem theoremC {p : ℕ} (α : Type) (hp : p.Prime) :
    (∀ M : Rep.{0} ℤ (Adic.Limit.Free α p), Finite M →
      ∀ n : ℕ, 3 ≤ n → IsZero (groupHomology M n)) ∧
    ∀ (U : Subgroup (Adic.Limit.Free α p)) (M : Rep.{0} ℤ U),
      Function.Injective (Adic.Delta.inclusions (Adic.Delta.groups (Adic.Delta.reps U)) M 2) ∧
      ∀ n : ℕ, 3 ≤ n →
        Function.Bijective (Adic.Delta.inclusions (Adic.Delta.groups (Adic.Delta.reps U)) M n) :=
  Adic.theoremC α hp

/-- C(ii) with arbitrary representatives. -/
alias theoremC_ii := Adic.Delta.theoremCii

/-- C.1 (co:proint), including unique divisibility in degrees at least three. -/
alias corollaryC1 := Adic.corollaryC1

/-- D (th:genus). Quotient isomorphisms are not required to commute with projections. -/
theorem theoremD {G H : Type} [Group G] [Group H] [Group.FG G] [Group.FG H]
    (hg : Revised.Nil.RTFN G) (hh : Revised.Nil.RTFN H)
    (same : ∀ i : ℕ, Nonempty ((G ⧸ lowerCentral G (i+1)) ≃* (H ⧸ lowerCentral H (i+1)))) :
    Subsingleton (Surface.second ℤ G) ↔ Subsingleton (Surface.second ℤ H) :=
  Revised.theoremD hg hh same

/-- E (th:residual). Both canonical maps have the specified kernel. -/
theorem theoremE {G : Type} [Group G] [Group.FG G] {m : ℕ} (h : Revised.Genus G m) :
    Classifying.FiniteModel (Revised.red G) ∧
    (∀ n : ℕ, 2 ≤ n → IsZero (groupHomology (Surface.trivial ℤ (Revised.red G)) n)) ∧
    (Revised.residual G).IsFinitelyNormallyGenerated ∧
    ⁅(⊤ : Subgroup G), Revised.residual G⁆ = Revised.residual G ∧
    (Revised.canonical .algebraic G).ker = Revised.residual G ∧
    (Revised.canonical .acyclic G).ker = Revised.residual G := by
  obtain ⟨model, _, _, _, vanish, fg, perfect, alg, acy, ker⟩ := Revised.theoremE h
  exact ⟨model, vanish, fg, perfect, ker _ _ (.inl alg), ker _ _ (.inr acy)⟩

/-- E.1 (co:loc), in the simplicial localization model. -/
alias corollaryE1 := Revised.Vogel.corollaryE1

/-- F(i) (th:links), the diagram criterion and algebraic Orr class.
See LinkApplications for the converse and the conditional equivalence. -/
alias theoremF_i_algebra := Orr.Diagram.theoremF_i_algebra
alias theoremF_i_geometric := Transport.CircleLink.theoremF_i_geometric

/-- F(ii), the compact ambient construction. No smooth ball is asserted. -/
alias theoremF_ii_compact := Transport.Slicing.theoremF_ii_compact
alias theoremF_ii_group := Transport.SphereLink.theoremF_ii_group
alias theoremF_ii_surgery := Transport.Slicing.theoremF_ii_surgery
alias theoremF_ii_unknot := Transport.Slicing.Unknot.theoremF_ii_unknot

/-- F(iii), the asphericity input to the PL argument. -/
alias theoremF_iii_aspherical := Revised.Vogel.theoremF_iii_aspherical

/-- G(i) (th:freequot), the groups and absence of a free splitting. -/
alias theoremG_i_indecomposable := Revised.Ribbon.theoremG_i_indecomposable
alias theoremG_ii_surgery := Orr.Diagram.surgery_stages
alias theoremG_iii_obstruction := Orr.Diagram.theoremG_iii_obstruction

/-- Proposition 7.1 (pr:oneprime), the one-prime vanishing theorem. -/
alias proposition71 := Adic.Hat.proposition71

/-- Remark 7.2 (rem:ico), the index-120 counterexample. -/
alias remark72 := Revised.Fibre.remark72

/-- Lemma 9.3 (le:cyclicimage), cyclicity of every free image of the ribbon block. -/
alias lemma93 := Revised.RibbonBlock.lemma93

end Parafree.Paper
