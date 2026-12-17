module

public import Parafree.HmlRibbonGroups

/-!
# Group and diagram implications of Theorem G

These results do not assume the existence of the geometrically constructed
tangles or a trace theorem. They do not assert that a given pair of surgeries
is homology cobordant.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology

open CategoryTheory Revised Orr

namespace Revised.Ribbon

variable {G H : Type} [Group G] [Group H] {m : ℕ}

/-- Transfer from the ribbon group to an exterior group as in §9.5.
The hypothesis in degree two follows from the ribbon presentation. -/
theorem tangle_quotient {β : Type} [Finite β] (a b : β → Fin m) (hm : 2 ≤ m)
    (hc : Covers a b) [Group.FG G] (q : G →* Model a b)
    (hq : Function.Surjective q) (h₁ : IsIso (inducedH q 1)) :
    Stages q ∧ CorankOne G ∧ Properties (red G) m ∧
    ∃ e : red G ≃* red (Model a b),
      e.toMonoidHom.comp (reduceGroup G) = (reduceGroup (Model a b)).comp q := by
  have hz : Limits.IsZero (Surface.second ℤ (Model a b)) :=
    ModuleCat.isZero_iff_subsingleton.mpr (second_zero a b)
  have hs := Stallings.compare_epi q h₁ (hz.epi _)
  obtain ⟨ht,hr,_⟩ := group_result a b hm hc
  have hg : Genus G m := fun n =>
    ⟨(MulEquiv.ofBijective _ (hs n)).trans (inverse ht n)⟩
  have hw := corank_of_stages hq hs hr
  obtain ⟨e,hi,he⟩ := Stallings.quotient_injection hs
  have ho : Function.Surjective e := by
    intro z
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (residual (Model a b)) z
    obtain ⟨t,rfl⟩ := hq y
    exact ⟨reduceGroup G t,DFunLike.congr_fun he t⟩
  exact ⟨hs,hw,properties hg hw,MulEquiv.ofBijective e ⟨hi,ho⟩,he⟩

end Revised.Ribbon

namespace Orr.Diagram

variable {α : Type} [LinearOrder α] [Finite α] {m : ℕ}

/-- The meridian map on zero surgery has all the same finite stages. -/
theorem surgery_stages (D : Diagram α) (h : D.presentation.Vanishing) :
    Stages (D.presentation.fill.comp D.presentation.m) :=
  Stages.composite (stages_of_epimorphism (q := D.presentation.fill) (QuotientGroup.mk'_surjective _)
    ((QuotientGroup.ker_mk' _).le.trans (D.presentation.filling_le h)))
    (D.presentation.nilIso h)

/-- Every epimorphism onto a free group of the full rank descends to
zero surgery. No linking-number input is required. -/
theorem surgery_epi (D : Diagram (Fin m)) (h : D.HomologyBoundary) :
    ∃ p : D.presentation.Filling →* FreeGroup (Fin m), Function.Surjective p := by
  obtain ⟨f,hf⟩ := h
  have hk : D.presentation.fillingKernel ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact D.epi_longitude hf i
  exact ⟨QuotientGroup.lift _ _ hk,QuotientGroup.lift_surjective_of_surjective _ _ hf hk⟩

theorem surgery_iff (D : Diagram (Fin m)) :
    D.HomologyBoundary ↔
      ∃ p : D.presentation.Filling →* FreeGroup (Fin m), Function.Surjective p := by
  refine ⟨D.surgery_epi,?_⟩
  rintro ⟨p,hp⟩
  exact ⟨p.comp D.presentation.fill,hp.comp (QuotientGroup.mk'_surjective _)⟩

/-- Persistence of a free quotient under a group epimorphism,
as used for a collapse map after infection. -/
theorem boundary_of_collapse {D E : Diagram (Fin m)}
    (f : D.presentation.GroupOf →* E.presentation.GroupOf) (hf : Function.Surjective f)
    (h : E.HomologyBoundary) : D.HomologyBoundary := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g.comp f,hg.comp hf⟩

theorem sublink_surgery (D : Diagram (Fin m)) (P : Fin m → Prop) [DecidablePred P]
    (h : D.HomologyBoundary) :
    Stages ((D.sublink P).presentation.fill.comp (D.sublink P).presentation.m) :=
  (D.sublink P).surgery_stages (D.sublink_vanishing P (D.boundary_vanishing h))

/-- The last obstruction in G(iii). The corank conclusion of G(ii)
for a candidate zero surgery rules out a homology boundary presentation. -/
theorem theoremG_iii_obstruction (J : Diagram (Fin 2))
    (h : Ribbon.CorankOne J.presentation.Filling) :
    ¬J.HomologyBoundary := by
  intro he
  obtain ⟨p,hp⟩ := J.surgery_epi he
  exact h.2 p hp

end Orr.Diagram
end Parafree.Pro.Homology

end
