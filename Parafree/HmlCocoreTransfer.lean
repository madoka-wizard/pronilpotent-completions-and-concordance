module

public import Parafree.HmlTopologicalSlice

/-!
# The actual map between the two closed exteriors after recognition of the pair
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

variable {m : ℕ} {L : SphereLink m} {X : Type} [TopologicalSpace X] [T2Space X]

namespace Filling

variable (F : Filling L X)


variable (g : F.Total ≃ₜ D5) (h : ∀ z : Round 4, g (F.boundary z) = rim z)

def slice (h : ∀ z : Round 4, g (F.boundary z) = rim z) : Slice L where
  tubes := {
    e := fun i => g ∘ F.chart i
    chart := fun i => g.isOpenEmbedding.comp (F.chart_open i)
    separate := fun he => F.normal.separate (g.injective he) }
  proper := fun i z v => (F.detect_boundary h _).trans
    (F.normal_boundary i (inclusion ball_subset_closedBall z)
      (mem_ball_zero_iff.mp z.property) v)
  boundary := fun i z v =>
    (congrArg g (F.boundary_on_tubes
      (i,inclusion ball_subset_closedBall z,v)).symm).trans (h _)

theorem slice_exterior : g '' F.exterior = (F.slice g h).exterior := by
  rw [exterior,g.image_compl,image_iUnion]
  apply congrArg (fun u : Set D5 => uᶜ)
  exact iUnion_congr fun i => (range_comp g (F.chart i)).symm

def carry (h : ∀ z : Round 4, g (F.boundary z) = rim z) :
    ↥F.exterior ≃ₜ ↥(F.slice g h).exterior :=
  (g.image F.exterior).trans (Homeomorph.setCongr (F.slice_exterior g h))

theorem carry_inclusion :
    (cmap (F.carry g h)).comp F.inclusionMap = (F.slice g h).includeExterior := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change g (F.inclusionMap z).val = rim z.val
  rw [F.inclusion_value,h]

theorem theoremF_ii_of_pair {o : Outside L} (hp : Projects F.edge o)
    (hb : F.BallPair) : TopologicalConclusion L o := by
  obtain ⟨e,he⟩ := F.align hb
  have hi := (F.projects hp).post (cmap (F.carry e he)) (homeo_pi _ _)
  rw [F.carry_inclusion] at hi
  exact ⟨_,hi,hi.data⟩

end Filling

end Slicing

end Parafree.Pro.Homology.Transport

end

