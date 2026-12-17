module

public import Parafree.HmlLinkCobordism
public import Parafree.HmlVogelCorollary

/-!
# Theorem F, §§9.1 and 9.4

A comparison of peripheral systems uses group homology. It need not be
realized by the exterior of embedded annuli. The geometric inputs in the
reductions below are separate hypotheses.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Orr

open CategoryTheory Revised

variable {G B C : Type} [Group G] [Group B] [Group C]

theorem Stages.composite {u : G →* B} {v : B →* C} (hv : Stages v) (hu : Stages u) :
    Stages (v.comp u) := by
  intro n
  have he : onStage (v.comp u) n = (onStage v n).comp (onStage u n) := by
    apply MonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral G n) x
    rfl
  rw [he]
  exact (hv n).comp (hu n)

theorem Stages.first_iso {u : G →* B} (h : Stages u) : IsIso (inducedH u 1) :=
  h_one _ (stage_full h) (linkMap h) (link_meridian h)

namespace Diagram

variable {α : Type} [LinearOrder α] (E : Diagram α)

/-- The retraction on meridians for a crossing-free diagram. -/
theorem no_crossings (h : ∀ i, E.count i = 0) :
    ∃ t : E.presentation.GroupOf →* FreeGroup α,
      (∀ x, t (E.presentation.m x) = x) ∧ Stages t ∧
      ∀ i, E.presentation.longitude i = 1 := by
  let a := FreeGroup.lift (fun x : Arc E.count => FreeGroup.of x.1)
  have hr : E.Relations a := by
    constructor
    · intro i j
      exact Fin.elim0 (Fin.cast (h i) j)
    · intro i
      simp only [a,FreeGroup.lift_apply_of]
      rfl
  obtain ⟨t,ht,_⟩ := E.universal a hr
  have he : t.comp E.presentation.m = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,Wirtinger.m_of,← MonoidHom.comp_apply,ht]
    exact FreeGroup.lift_apply_of
  have hm (x) : t (E.presentation.m x) = x := DFunLike.congr_fun he x
  refine ⟨t,hm,?_,?_⟩
  · intro n
    have hl : Function.LeftInverse (onStage t n) (onStage E.presentation.m n) := by
      intro x
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral (FreeGroup α) n) x
      exact congrArg (quot _ n) (hm a)
    refine ⟨?_,hl.surjective⟩
    intro x y hh
    obtain ⟨b,rfl⟩ := E.presentation.stage_surjective n x
    obtain ⟨c,rfl⟩ := E.presentation.stage_surjective n y
    rw [hl b,hl c] at hh
    rw [hh]
  · intro i
    have hw : E.self i = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact Fin.elim0 (Fin.cast (h i) j)
    change E.presentation.arc
      (FreeGroup.of (E.presentation.first i) ^ (-E.self i) * E.successive i (E.count i)) = 1
    rw [hw,neg_zero,zpow_zero,one_mul,h,successive,map_one]

variable {m : ℕ} (D : Diagram (Fin m))

/-- When the invariants vanish, the comparison with a trivial diagram
can use the concrete common target Q = G / γω G. -/
theorem comparison_to_unlink (h : D.presentation.Vanishing)
    (e : Fin m ≃ α) (hE : ∀ i, E.count i = 0) :
    Nonempty (D.PeripheralComparison E (red D.presentation.GroupOf)) := by
  obtain ⟨t,hm,ht,hl⟩ := E.no_crossings hE
  let q := reduceGroup D.presentation.GroupOf
  have hq : Stages q := stages_of_epimorphism (QuotientGroup.mk'_surjective _)
    (QuotientGroup.ker_mk' _).le
  let r := (FreeGroup.freeGroupCongr e.symm).toMonoidHom
  have hr : Stages r := stages_of_epimorphism (FreeGroup.freeGroupCongr e.symm).surjective
    (((MonoidHom.ker_eq_bot_iff r).mpr (FreeGroup.freeGroupCongr e.symm).injective).le.trans bot_le)
  let u := q.comp (D.presentation.m.comp (r.comp t))
  have hu : Stages u := hq.composite ((D.presentation.nilIso h).composite (hr.composite ht))
  have hz := parafree_homology
    (D.presentation.genus_of_vanishing h m (Equiv.refl _)).parafree 2 le_rfl
  refine ⟨⟨e,q,u,hq.first_iso,hz.epi _,hu.first_iso,hz.epi _,?_⟩⟩
  intro i
  refine ⟨1,?_,?_⟩
  · rw [one_mul,inv_one,mul_one]
    have he : r (FreeGroup.of (e i)) = FreeGroup.of i := by
      change FreeGroup.map e.symm (FreeGroup.of (e i)) = _
      rw [FreeGroup.map.of,e.symm_apply_apply]
    change _ = q (D.presentation.m (r (t (E.presentation.m (FreeGroup.of (e i))))))
    rw [hm,he]
  · rw [hl,map_one,one_mul,inv_one,mul_one]
    exact (QuotientGroup.eq_one_iff _).mpr (D.presentation.vanishing_iff.mp h i)

/-- An exact algebraic characterization, with no extra hypotheses. -/
theorem boundary_iff : D.presentation.Vanishing ↔ D.BoundaryComparison := by
  refine ⟨fun h => ?_,of_boundary_comparison⟩
  let J : Diagram (Fin m) := ⟨fun _ => 0, fun _ j => Fin.elim0 j, fun _ _ => false⟩
  obtain ⟨t,ht,_,_⟩ := J.no_crossings (fun _ => rfl)
  let P : Fin m → Prop := fun _ => True
  let e : Fin m ≃ Subtype P := (Equiv.subtypeUnivEquiv (p := P) (fun _ => True.intro)).symm
  let _ : DecidablePred P := fun _ => isTrue True.intro
  refine ⟨m,J,P,inferInstance,⟨t,fun x => ⟨J.presentation.m x,ht x⟩⟩,
    red D.presentation.GroupOf,inferInstance,?_⟩
  exact comparison_to_unlink (J.sublink P) D h e (fun _ => rfl)

end Diagram
end Parafree.Pro.Homology.Orr

end
