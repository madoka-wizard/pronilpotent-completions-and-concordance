module

public import Parafree.HmlMarkedAmbient

/-!
# Theorem F(ii) with a compact simply connected ambient in place of a five-ball
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing


variable {m : ℕ} {L : SphereLink m} {X : Type} [TopologicalSpace X] [T2Space X]

def Filling.realization (F : Filling L X) {o : Outside L} (c : Computed F o) :
    Ambient L where
  space := F.Total
  compact := c.1
  separated := c.2.1
  simple := c.2.2.1
  sphere := F.boundary
  marked := F.boundary_closed
  tubes := F.normal
  proper := fun i z v => F.normal_boundary i (inclusion ball_subset_closedBall z)
    (mem_ball_zero_iff.mp z.property) v
  boundary := fun i z v => (F.boundary_on_tubes (i,inclusion ball_subset_closedBall z,v)).symm

theorem Filling.exact_realization (F : Filling L X) {o : Outside L} (c : Computed F o) :
    Projects (F.realization c).includeExterior o := by
  have he : (F.realization c).includeExterior = F.inclusionMap :=
    ContinuousMap.ext fun z => Subtype.ext (F.inclusion_value z).symm
  rw [he]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := c
  exact h

/-- No bordism, loop representatives, topology of the exterior or
fundamental group input is assumed. The constructed ambient need not be
a manifold. The normal charts of the link itself are part of L. -/
theorem theoremF_ii_compact (L : SphereLink m) :
    ∃ W : Ambient L, IsEmbedding W.includeExterior ∧
      ∀ o : Outside L, Projects W.includeExterior o ∧
        Function.Surjective (FundamentalGroup.map W.includeExterior o) ∧
        (FundamentalGroup.map W.includeExterior o).ker =
          Revised.residual (FundamentalGroup (Outside L) o) ∧
        Orr.Stages (FundamentalGroup.map W.includeExterior o) := by
  have : PathConnectedSpace (Outside L) :=
    isPathConnected_iff_pathConnectedSpace.mp (SphereLink.connected L)
  obtain ⟨o⟩ := (inferInstance : Nonempty (Outside L))
  obtain ⟨k,a,_,c⟩ := compact_model L o
  have := body_separated L o a
  let F := canonical L o a
  let W := F.realization c
  refine ⟨W,W.embedded,fun z => ?_⟩
  have h := (F.exact_realization c).at_path (PathConnectedSpace.somePath o z)
  exact ⟨h,h.data⟩

end Slicing

end Parafree.Pro.Homology.Transport

end

