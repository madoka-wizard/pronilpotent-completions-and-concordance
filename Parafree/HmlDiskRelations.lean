module

public import Parafree.HmlRelationGraph

/-!
# The new space kills each specified relation and retains a copy of the original space
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

namespace Relations

variable {n : ℕ} {A : Type} [TopologicalSpace A] [T2Space A] {o : A}
    (a : Fin n → Path o o)


theorem contract_D2 : ContractibleSpace D2 :=
  (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨0,mem_closedBall_self zero_le_one⟩

theorem embedded : IsEmbedding (includeOld a) :=
  (disks a).weld.emb_left.isEmbedding.comp
    (IsEmbedding.of_comp bottom.continuous continuous_fst IsEmbedding.id)

omit [T2Space A] in
theorem bottom_bij (x : A) : Function.Bijective (FundamentalGroup.map bottom x) := by
  have := contract_D2
  have he := pi_left bottom (fstMap A D2) (fun _ => rfl) x
  have ht := pi_fst (Y := A) (contractible_pi D2) (bottom x)
  exact ⟨Function.Injective.of_comp he.1,fun g => by
    obtain ⟨v,hv⟩ := he.2 (FundamentalGroup.map (fstMap A D2) (bottom x) g)
    exact ⟨v,ht.1 hv⟩⟩

theorem surjective [PathConnectedSpace A] (x : A) :
    Function.Surjective (FundamentalGroup.map (includeOld a) x) := by
  have := contract_D2
  have := loop_connected
  rw [includeOld,pi_comp]
  exact ((disks a).onto _).comp (bottom_bij x).2

def radialPoint (z : D2) (t : I) : D2 :=
  ⟨t.val • z.val,by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    exact mul_le_one₀ t.property.2 (norm_nonneg _) (mem_closedBall_zero_iff.mp z.property)⟩

theorem cone_path (i : Fin n) : Annulus ((a i).map (includeOld a).continuous)
    (circuit.map (((disks a).into.comp ((disks a).wall i)).continuous)) := by
  have hr : Continuous (fun z : I × I => radialPoint (offset i (circuit z.2)) z.1) := by
    have hv : Continuous (fun z : I × I => offset i (circuit z.2)) :=
      ((graph_continuous a).comp
        (continuous_const.prodMk (circuit.continuous.comp continuous_snd))).snd
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp hv)
  let H : C(I × I,(disks a).Space) :=
    ⟨fun z => (disks a).into (a i z.2,radialPoint (offset i (circuit z.2)) z.1),
      (disks a).into.continuous.comp ((Path.continuous (a i) |>.comp continuous_snd).prodMk hr)⟩
  refine ⟨⟨H,fun t => ?_,fun t => ?_⟩,fun t => ?_⟩
  · apply congrArg (disks a).into
    exact Prod.ext rfl (Subtype.ext (zero_smul ℝ _))
  · apply congrArg (disks a).into
    exact Prod.ext (along (a i) t).symm (Subtype.ext (one_smul ℝ _))
  change (disks a).into (a i 0,radialPoint (offset i (circuit 0)) t) =
    (disks a).into (a i 1,radialPoint (offset i (circuit 1)) t)
  rw [circuit.source,circuit.target,(a i).source,(a i).target]

end Relations

end Slicing

end Parafree.Pro.Homology.Transport

end

