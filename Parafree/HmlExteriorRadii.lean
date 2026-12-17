module

public import Parafree.HmlDeformationGroup

/-!
# Radial descriptions of both exteriors and the deformation of the annulus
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


theorem disk_range (v : D5) : v ∈ C.disk.exterior ↔ 1/2 ≤ C.size v := by
  rw [← not_lt]
  constructor
  · intro h hn
    obtain ⟨⟨z,w⟩,rfl⟩ := C.put.surjective v
    rw [C.size_put] at hn
    obtain ⟨a,rfl⟩ := (coord_range z).mpr (lt_trans hn (by norm_num))
    have ha : ‖a‖ < 1 := (half a).mp hn
    exact h (mem_iUnion.mpr ⟨0,(⟨a,mem_ball_zero_iff.mpr ha⟩,w),rfl⟩)
  intro h hn
  obtain ⟨i,⟨z,v⟩,rfl⟩ := mem_iUnion.mp hn
  apply h
  change C.size (C.put (coord z.val,v)) < _
  rw [C.size_put]
  exact (half _).mpr (mem_ball_zero_iff.mp z.property)

theorem link_range (x : Round 4) :
    x ∈ SphereLink.exterior C.link ↔ 1/2 ≤ C.size (rim x) := by
  rw [← C.disk.sphere_section,C.disk_range]

abbrev Core := LoopSphere × D3

def core : C(Core,D5) := ⟨fun z => C.put (rim z.1,z.2),
  C.put.continuous.comp ((rim_continuous.comp continuous_fst).prodMk continuous_snd)⟩

theorem core_embedding : IsEmbedding C.core :=
  C.put.isEmbedding.comp ((rim_continuous.isClosedEmbedding rim_inj).isEmbedding.prodMap
    IsEmbedding.id)

theorem core_range (x : D5) : x ∈ range C.core ↔ C.size x = 1 := by
  constructor
  · rintro ⟨⟨a,v⟩,rfl⟩
    change C.size (C.put (rim a,v)) = _
    rw [C.size_put]
    exact skin_norm _
  obtain ⟨⟨z,v⟩,rfl⟩ := C.put.surjective x
  rw [C.size_put]
  intro h
  obtain ⟨a,rfl⟩ := (on_rim z).mpr h
  exact ⟨(a,v),rfl⟩

theorem core_boundary (x : Core) : ‖(C.core x).val‖ = 1 := by
  change ‖(C.put (rim x.1,x.2)).val‖ = _
  rw [C.norm]
  change max ‖x.1.val‖ ‖x.2.val‖ = _
  rw [skin_norm,max_eq_left (mem_closedBall_zero_iff.mp x.2.property)]

def flow : C(I × D5,D5) :=
  ⟨fun z => C.put (Radial.expand (C.put.symm z.2).1 z.1,(C.put.symm z.2).2),
    C.put.continuous.comp ((Radial.expand_continuous.comp
      (((C.put.symm.continuous.comp continuous_snd).fst).prodMk continuous_fst)).prodMk
        (C.put.symm.continuous.comp continuous_snd).snd)⟩

theorem flow_put (t : I) (p : D2 × D3) :
    C.flow (t,C.put p) = C.put (Radial.expand p.1 t,p.2) := by
  change C.put (Radial.expand (C.put.symm (C.put p)).1 t,(C.put.symm (C.put p)).2) = _
  rw [C.put.symm_apply_apply]

theorem fixed (y : Core) (t : I) : C.flow (t,C.core y) = C.core y := by
  change C.flow (t,C.put (rim y.1,y.2)) = _
  rw [C.flow_put]
  exact congrArg C.put (Prod.ext (Radial.fix_edge y.1 t) rfl)

end ProductChart

end Unknot

end Slicing

end Parafree.Pro.Homology.Transport

end

