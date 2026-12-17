module

public import Parafree.HmlExteriorFlow

/-!
# Bijection for the actual inclusion of exteriors of the standard sphere and its disk
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

namespace Unknot

namespace ProductChart

variable (C : ProductChart)


def source : C(Outside C.link,D5) :=
  ⟨fun z => rim z.val,rim_continuous.comp continuous_subtype_val⟩

theorem source_range (z : D5) :
    z ∈ range C.source ↔ ‖z.val‖ = 1 ∧ 1/2 ≤ C.size z := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨skin_norm _,(C.link_range _).mp x.property⟩
  rintro ⟨h,h'⟩
  obtain ⟨x,rfl⟩ := (on_rim z).mpr h
  exact ⟨⟨x,(C.link_range x).mpr h'⟩,rfl⟩

theorem source_bij :
    ∃ s : C(Core,Outside C.link), C.source.comp s = C.core ∧
      ∀ o, Function.Bijective (FundamentalGroup.map s o) := by
  apply C.transfer_core C.source
  · exact (rim_continuous.isClosedEmbedding rim_inj).isEmbedding.comp IsEmbedding.subtypeVal
  · exact fun z => (C.link_range _).mp z.property
  · intro z t
    exact (C.source_range _).mpr ⟨C.boundary_flow _ _ (skin_norm z.val),
      ((C.link_range _).mp z.property).trans (C.increasing _ _)⟩
  intro y
  refine (C.source_range _).mpr ⟨C.core_boundary _,?_⟩
  rw [(C.core_range _).mp (mem_range_self y)]
  norm_num

theorem target_bij :
    ∃ t : C(Core,↥C.disk.exterior), (valMap C.disk.exterior).comp t = C.core ∧
      ∀ o, Function.Bijective (FundamentalGroup.map t o) := by
  apply C.transfer_core (valMap C.disk.exterior) IsEmbedding.subtypeVal
  · exact fun z => (C.disk_range _).mp z.property
  · intro z t
    exact ⟨⟨_,(C.disk_range _).mpr
      (((C.disk_range _).mp z.property).trans (C.increasing _ _))⟩,rfl⟩
  intro y
  have h := (C.core_range _).mp (mem_range_self y)
  exact ⟨⟨_,(C.disk_range (C.core y)).mpr (by rw [h]; norm_num)⟩,rfl⟩

theorem exact_inclusion :
    ∃ o : Outside C.link, Function.Bijective (FundamentalGroup.map C.disk.includeExterior o) ∧
      Nonempty (FundamentalGroup (Outside C.link) o ≃* Multiplicative ℤ) := by
  obtain ⟨s,hs,hi⟩ := C.source_bij
  obtain ⟨t,ht,hj⟩ := C.target_bij
  have he : C.disk.includeExterior.comp s = t := by
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext ((DFunLike.congr_fun hs x).trans (DFunLike.congr_fun ht x).symm)
  have := loop_connected
  have : ContractibleSpace D3 :=
    (convex_closedBall (0:Three) 1).contractibleSpace ⟨0,mem_closedBall_self zero_le_one⟩
  obtain ⟨o⟩ := (inferInstance : Nonempty Core)
  have hf : Function.Bijective (FundamentalGroup.map C.disk.includeExterior (s o) ∘
      FundamentalGroup.map s o) := (pi_comp_bij _ _ _).mp (he.symm ▸ hj o)
  let e := MulEquiv.ofBijective _ (hi o)
  let d := MulEquiv.ofBijective _ (pi_fst (Y := LoopSphere) (contractible_pi D3) o)
  refine ⟨s o,⟨?_,fun y => ?_⟩,⟨e.symm.trans (d.trans (turns o.1))⟩⟩
  · intro a b h
    obtain ⟨x,rfl⟩ := (hi o).2 a
    obtain ⟨y,rfl⟩ := (hi o).2 b
    exact congrArg _ (hf.1 h)
  obtain ⟨x,h⟩ := hf.2 y
  exact ⟨_,h⟩

end ProductChart

end Unknot

end Slicing

end Parafree.Pro.Homology.Transport

end

