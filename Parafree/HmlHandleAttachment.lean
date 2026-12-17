module

public import Parafree.HmlZeroSurgery

/-!
# Attaching all the five-dimensional two-handles to an embedded copy of zero surgery
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

variable {m : ℕ} {L : SphereLink m} {X : Type} [TopologicalSpace X] [T2Space X]


/-- This records just the embedding of the prescribed surgery space.
In particular no fundamental group property is part of this structure. -/
structure Filling (L : SphereLink m) (X : Type) [TopologicalSpace X] where
  inc : Zero L → X
  emb : IsEmbedding inc

namespace Filling

variable (F : Filling L X)

def edge : C(Outside L,X) :=
  ⟨F.inc ∘ (surgery L).left,F.emb.continuous.comp (surgery L).emb_left.continuous⟩

omit [T2Space X] in
theorem edge_embedding : IsEmbedding F.edge := F.emb.comp (surgery L).emb_left.isEmbedding

def attach : Gluing X (Handles m) (Feet m) where
  a := F.inc ∘ (surgery L).right
  b := foot
  ha := (F.emb.continuous.comp (surgery L).emb_right.continuous).isClosedEmbedding
    (F.emb.injective.comp (surgery L).right_inj)
  hb := foot_closed

abbrev Total := F.attach.Space

theorem compact [CompactSpace X] : CompactSpace F.Total := by
  unfold Total Gluing.Space
  infer_instance

theorem separated : T2Space F.Total := F.attach.hausdorff

def side (z : Links m) : F.Total := F.attach.right (face z)

def old : C(Outside L,F.Total) :=
  ⟨F.attach.left ∘ F.edge,F.attach.emb_left.continuous.comp F.edge.continuous⟩

theorem agrees (z : Joint m) : F.old (port L z) = F.side (innerEdge z) :=
  (congrArg (F.attach.left ∘ F.inc) ((surgery L).glue z)).trans
    (F.attach.glue (outerEdge z))

def boundaryMap : C((original L).Space,F.Total) :=
  (original L).desc F.old F.side F.old.continuous
    (F.attach.emb_right.continuous.comp face_closed.continuous) F.agrees

theorem boundary_injective : Function.Injective F.boundaryMap := by
  apply Gluing.desc_injective _ _ _ _ _ _
    (F.attach.left_inj.comp F.edge_embedding.injective)
    (F.attach.right_inj.comp face_closed.injective)
  intro x y he
  obtain ⟨u,hu,hv⟩ := F.attach.meet.mp he
  obtain ⟨z,rfl,rfl⟩ := corner hv
  obtain ⟨w,hw,he'⟩ := (surgery L).meet.mp (F.emb.injective hu.symm)
  have hw' : w = z := outer_closed.injective he'
  exact ⟨z,hw' ▸ hw,rfl⟩

def boundary : C(Round 4,F.Total) := F.boundaryMap.comp (cmap (sphere_four L).symm)

theorem boundary_closed : IsClosedEmbedding F.boundary := by
  have := F.separated
  exact F.boundary.continuous.isClosedEmbedding
    (F.boundary_injective.comp (sphere_four L).symm.injective)

theorem boundary_on_outside (x : Outside L) : F.boundary x.val = F.old x := by
  change F.boundaryMap ((sphere_four L).symm (sphere_four L ((original L).left x))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem boundary_on_tubes (z : Links m) : F.boundary (tubes L z) = F.side z := by
  change F.boundaryMap ((sphere_four L).symm (sphere_four L ((original L).right z))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

end Filling

end Slicing

end Parafree.Pro.Homology.Transport

end

