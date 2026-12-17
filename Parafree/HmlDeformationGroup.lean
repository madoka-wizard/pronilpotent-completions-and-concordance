module

public import Parafree.HmlStandardDisk

/-!
# Computing the map on fundamental groups from a deformation relative to a subspace
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

namespace Unknot


variable {Y X : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem relative_bijective (s : C(Y,X)) (he : IsEmbedding s) (o : Y)
    (H : C(I × X,X)) (hs : ∀ x, H (0,x) = x)
    (ht : ∀ x, H (1,x) ∈ range s) (hf : ∀ y t, H (t,s y) = s y) :
    Function.Bijective (FundamentalGroup.map s o) := by
  constructor
  · let u : C(X,↥(range s)) := ⟨fun x => ⟨_,ht x⟩,
      (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    let r := (cmap he.toHomeomorph.symm).comp u
    apply Function.Injective.of_comp (f := FundamentalGroup.map r (s o))
    apply (pi_left s r _ o).1
    intro y
    apply he.injective
    exact (congrArg Subtype.val (he.toHomeomorph.apply_symm_apply (u (s y)))).trans (hf y 1)
  apply Routes.onto_of_return s he o
  intro p
  let q : Path (s o) (s o) :=
    ⟨⟨fun t => H (1,p t),H.continuous.comp (continuous_const.prodMk p.continuous)⟩,
      by change H (1,p 0) = _; rw [p.source,hf],by change H (1,p 1) = _; rw [p.target,hf]⟩
  refine ⟨q,fun t => ht _,Path.Homotopic.Quotient.eq.mpr ?_⟩
  let W : C(I × I,X) := ⟨fun z => H (z.1,p z.2),
    H.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))⟩
  refine ⟨⟨⟨W,fun t => hs _,fun _ => rfl⟩,fun t z hz => ?_⟩⟩
  change H (t,p z) = p z
  rcases hz with rfl | rfl
  · rw [p.source,hf]
  rw [p.target,hf]

theorem project_if_abelian (s : C(Y,X)) (o : Y)
    (h : Function.Bijective (FundamentalGroup.map s o))
    (e : FundamentalGroup Y o ≃* Multiplicative ℤ) : Projects s o := by
  open Revised in
    have : IsMulCommutative (FundamentalGroup Y o) :=
      ⟨⟨fun a b => e.injective (by rw [map_mul,map_mul,mul_comm])⟩⟩
    have hr : Revised.residual (FundamentalGroup Y o) = ⊥ := by
      apply bot_unique
      apply le_trans (iInf_le (fun n => lowerCentral (FundamentalGroup Y o) n) 1)
      exact (commutator_eq_bot _).le
    have hk : KillsExactly (FundamentalGroup.map s o) ∅ :=
      ⟨h.2,by rw [Subgroup.normalClosure_empty,MonoidHom.ker_eq_bot_iff]; exact h.1⟩
    apply hk.identify (q := reduceGroup _) (QuotientGroup.mk'_surjective _)
    rw [Subgroup.normalClosure_empty,← hr]
    exact (QuotientGroup.ker_mk' _).symm

end Unknot

end Slicing

end Parafree.Pro.Homology.Transport

end

