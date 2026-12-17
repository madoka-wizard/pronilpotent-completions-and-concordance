module

public import Parafree.HmlFromDiagram
public import Parafree.HmlGConsequences
public import Parafree.HmlStallingsCochran

/-!
# Consequences for longitudes and geometric concordance

The homology cylinder in Proposition 9.1 supplies a free marking and a
family of elements. The argument below works for any such group data.
For Theorem F(i) only the lower end of the concordance has to be identified
with a diagram. Realization in the forward direction is a separate premise.
-/

@[expose] public section
noncomputable section

namespace Parafree.Paper

open Pro Pro.Homology Pro.Homology.Revised Pro.Homology.Transport
open CategoryTheory CategoryTheory.Limits

variable {m : ℕ}

/-- Proposition 9.1 for a marked group, with no restriction on the index set
of the extended longitudes. The two homological inputs imply the stage
isomorphisms by Stallings' theorem. -/
theorem proposition91_group {G B : Type} [Group G] [Group B] [Group.FG G]
    {μ : FreeGroup (Fin m) →* G} (h₁ : IsIso (Orr.inducedH μ 1))
    (h₂ : IsZero (Surface.second ℤ G)) {j : G →* B} (hj : Acyclic.IsClosure j)
    {ι : Type} (longitudes : ι → G) :
    (∀ n : ℕ, ∀ i, quot G n (longitudes i) = 1) ↔ ∀ i, j (longitudes i) = 1 := by
  have hg := Stallings.meridian_genus (Stallings.meridian_stages h₁ h₂)
  have hk := ((acyclic_iff j).mpr hj).kernel hg
  constructor
  · intro h i
    rw [← MonoidHom.mem_ker, hk, Subgroup.mem_iInf]
    exact fun n => quot_eq_one.mp (h n i)
  · intro h n i
    have hi : longitudes i ∈ j.ker := MonoidHom.mem_ker.mpr (h i)
    rw [hk, Subgroup.mem_iInf] at hi
    exact quot_eq_one.mpr (hi n)

/-- A round concordance with a peripheral marking at its input and an
inherited sublink of a homology boundary link at its output. -/
def ConcordantSublink (D : Orr.Diagram (Fin m)) : Prop :=
  ∃ (C : RoundConcordance m) (x : Fin m → TorusCollar m),
    Nonempty (Peripheral D (C.boundary 0) C.tube.low x) ∧ CircleLink.Upper C

/-- The converse in F(i) and the two diagram consequences use no realization hypothesis. -/
theorem theoremF_i_converse {D : Orr.Diagram (Fin m)} (h : ConcordantSublink D) :
    D.presentation.Vanishing ∧ D.decideMilnor = true ∧
      ∀ hv : D.presentation.Vanishing, D.presentation.universalClass hv = 0 := by
  obtain ⟨C, x, ⟨M⟩, hu⟩ := h
  exact CircleLink.theoremF_i_converse C M hu

/-- The remaining implication is precisely the realization of Levine data
in the round model. This theorem does not assume a diagram at the upper end. -/
theorem theoremF_i_of_realization (D : Orr.Diagram (Fin m))
    (realize : D.LevineData → ConcordantSublink D) :
    (D.presentation.Vanishing ↔ ConcordantSublink D) ∧
    (D.decideMilnor = true ↔ ConcordantSublink D) ∧
    (∀ h : D.presentation.Vanishing, D.presentation.universalClass h = 0) := by
  have e : D.presentation.Vanishing ↔ ConcordantSublink D :=
    ⟨fun h => realize (D.theoremF_i_algebra.1.mp h), fun h => (theoremF_i_converse h).1⟩
  exact ⟨e, D.decideMilnor_spec.trans e, D.universal_orr⟩

/-- Under the same hypothesis the meridians of zero surgery give the
isomorphisms needed in G(ii), independently of any cobordism obstruction. -/
theorem theoremG_ii_stages {D : Orr.Diagram (Fin m)} (h : ConcordantSublink D) :
    Orr.Stages (D.presentation.fill.comp D.presentation.m) :=
  D.surgery_stages (theoremF_i_converse h).1

end Parafree.Paper
