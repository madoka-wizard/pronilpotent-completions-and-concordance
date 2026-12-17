module

public import Parafree.HmlGlueMaps

/-!
# Standard disks, attaching regions and the two faces of a five-dimensional handle
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing


abbrev UnitDisk (E : Type) [NormedAddCommGroup E] := ↥(closedBall (0:E) 1)
abbrev D2 := UnitDisk ℂ
abbrev D3 := UnitDisk Three
abbrev D5 := UnitDisk (EuclideanSpace ℝ (Fin 5))
abbrev Joint (m : ℕ) := Fin m × LoopSphere × Round 2
abbrev Links (m : ℕ) := Fin m × D2 × Round 2
abbrev Feet (m : ℕ) := Fin m × LoopSphere × D3
abbrev Handles (m : ℕ) := Fin m × D2 × D3

variable {m : ℕ} {E : Type} [NormedAddCommGroup E]

def rim (x : Skin E) : UnitDisk E := ⟨x.val,mem_closedBall_zero_iff.mpr (skin_norm x).le⟩

def center (E : Type) [NormedAddCommGroup E] : UnitDisk E :=
  ⟨0,mem_closedBall_self zero_le_one⟩

theorem rim_continuous : Continuous (rim (E := E)) :=
  continuous_subtype_val.subtype_mk _

theorem rim_inj : Function.Injective (rim (E := E)) := fun _ _ h =>
  Subtype.ext (congrArg (fun z : UnitDisk E => z.val) h)

theorem on_rim (z : UnitDisk E) : z ∈ range rim ↔ ‖z.val‖ = 1 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact skin_norm x
  exact fun h => ⟨⟨_,mem_sphere_zero_iff_norm.mpr h⟩,rfl⟩

def innerEdge (p : Joint m) : Links m := (p.1,rim p.2.1,p.2.2)
def outerEdge (p : Joint m) : Feet m := (p.1,p.2.1,rim p.2.2)
def foot (p : Feet m) : Handles m := (p.1,rim p.2.1,p.2.2)
def face (p : Links m) : Handles m := (p.1,p.2.1,rim p.2.2)

theorem inner_closed : IsClosedEmbedding (innerEdge (m := m)) := by
  apply Continuous.isClosedEmbedding
  · exact continuous_fst.prodMk ((rim_continuous.comp continuous_snd.fst).prodMk continuous_snd.snd)
  exact fun _ _ h => Prod.ext (Prod.mk.inj h).1
    (Prod.ext (rim_inj (Prod.mk.inj (Prod.mk.inj h).2).1) (Prod.mk.inj (Prod.mk.inj h).2).2)

theorem outer_closed : IsClosedEmbedding (outerEdge (m := m)) := by
  apply Continuous.isClosedEmbedding
  · exact continuous_fst.prodMk (continuous_snd.fst.prodMk (rim_continuous.comp continuous_snd.snd))
  exact fun _ _ h => Prod.ext (Prod.mk.inj h).1
    (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (rim_inj (Prod.mk.inj (Prod.mk.inj h).2).2))

theorem foot_closed : IsClosedEmbedding (foot (m := m)) := by
  apply Continuous.isClosedEmbedding
  · exact continuous_fst.prodMk ((rim_continuous.comp continuous_snd.fst).prodMk continuous_snd.snd)
  exact fun _ _ h => Prod.ext (Prod.mk.inj h).1
    (Prod.ext (rim_inj (Prod.mk.inj (Prod.mk.inj h).2).1) (Prod.mk.inj (Prod.mk.inj h).2).2)

theorem face_closed : IsClosedEmbedding (face (m := m)) := by
  apply Continuous.isClosedEmbedding
  · exact continuous_fst.prodMk (continuous_snd.fst.prodMk (rim_continuous.comp continuous_snd.snd))
  exact fun _ _ h => Prod.ext (Prod.mk.inj h).1
    (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (rim_inj (Prod.mk.inj (Prod.mk.inj h).2).2))

theorem corner {x : Feet m} {y : Links m} (he : foot x = face y) :
    ∃ z, outerEdge z = x ∧ innerEdge z = y := by
  rcases x with ⟨i,z,u⟩
  rcases y with ⟨j,w,v⟩
  change (i,rim z,u) = (j,w,rim v) at he
  obtain ⟨rfl,h⟩ := Prod.mk.inj he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact ⟨(i,z,v),rfl,rfl⟩

end Slicing

end Parafree.Pro.Homology.Transport

end

