module

public import Parafree.HmlPlaneShrink

/-!
# The standard disk in the product pair and its framed boundary link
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


def lateral : C(ℂ × Round 2,D5) :=
  ⟨fun z => C.put (coord z.1,rim z.2),
    C.put.continuous.comp ((open_coord.continuous.comp continuous_fst).prodMk
      (rim_continuous.comp continuous_snd))⟩

theorem lateral_norm (z) : ‖(C.lateral z).val‖ = 1 := by
  change ‖(C.put (coord z.1,rim z.2)).val‖ = _
  rw [C.norm]
  change max ‖shrink z.1‖ ‖z.2.val‖ = _
  rw [skin_norm,max_eq_right (shrink_lt _).le]

def tube : C(ℂ × Round 2,Round 4) := edge C.lateral C.lateral_norm

theorem tube_eq (a : ℂ) (v : Round 2) :
    rim (C.tube (a,v)) = C.put (coord a,rim v) := edge_eq _ _ _

def size (x : D5) : ℝ := ‖(C.put.symm x).1.val‖

theorem size_put (z) : C.size (C.put z) = ‖z.1.val‖ := by
  rw [size,C.put.symm_apply_apply]

theorem tube_range (x : Round 4) : x ∈ range C.tube ↔ C.size (rim x) < 1 := by
  constructor
  · rintro ⟨⟨a,v⟩,rfl⟩
    rw [C.tube_eq,C.size_put]
    exact shrink_lt _
  intro h
  obtain ⟨⟨z,v⟩,he⟩ := C.put.surjective (rim x)
  rw [← he,C.size_put] at h
  obtain ⟨a,rfl⟩ := (coord_range z).mpr h
  have hm := C.norm (coord a,v)
  rw [he] at hm
  change ‖x.val‖ = max ‖(coord a).val‖ ‖v.val‖ at hm
  rw [skin_norm,max_def] at hm
  have hv : ‖v.val‖ = 1 := by
    split at hm
    · exact hm.symm
    exact False.elim (h.ne hm.symm)
  obtain ⟨w,rfl⟩ := (on_rim v).mpr hv
  exact ⟨(a,w),rim_inj ((C.tube_eq _ _).trans he)⟩

theorem tube_open : IsOpenEmbedding C.tube := by
  have hi : IsEmbedding C.lateral :=
    C.put.isEmbedding.comp (open_coord.isEmbedding.prodMap
      (rim_continuous.isClosedEmbedding rim_inj).isEmbedding)
  have he : IsEmbedding (rim ∘ C.tube) := by
    rw [show rim ∘ C.tube = C.lateral from funext (edge_eq _ _)]
    exact hi
  refine ⟨IsEmbedding.of_comp C.tube.continuous rim_continuous he,?_⟩
  rw [show range C.tube = {x | C.size (rim x) < 1} from Set.ext (C.tube_range)]
  exact isOpen_lt (continuous_subtype_val.comp (C.put.symm.continuous.comp
    rim_continuous).fst).norm continuous_const

def link : SphereLink 1 :=
  ⟨fun _ => C.tube,fun _ => C.tube_open,fun _ => Subsingleton.elim _ _⟩

def disk : Slice C.link where
  tubes := {
    e := fun _ p => C.put (coord p.1.val,p.2)
    chart := fun _ => C.put.isOpenEmbedding.comp
      ((open_coord.comp isOpen_ball.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id)
    separate := fun _ => Subsingleton.elim _ _ }
  proper := by
    intro i z v
    change ‖(C.put (coord z.val,v)).val‖ = 1 ↔ _
    rw [C.norm]
    change max ‖shrink z.val‖ ‖v.val‖ = 1 ↔ _
    have hs := shrink_lt z.val
    constructor
    · rw [max_def]
      split <;> intro h <;> linarith
    intro hv
    rw [hv,max_eq_right hs.le]
  boundary := fun _ z v => (C.tube_eq z.val v).symm

end ProductChart

end Unknot

end Slicing

end Parafree.Pro.Homology.Transport

end

