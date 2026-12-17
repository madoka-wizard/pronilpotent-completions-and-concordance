module

public import Parafree.HmlHandleAttachment

/-!
# Disjoint cocores, their parametrized boundary spheres and proper intersection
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


def patch (i : Fin m) (p : D2 × D3) : F.Total := F.attach.right (i,p)

def cocore (i : Fin m) (v : D3) : F.Total := F.patch i (center ℂ,v)

theorem patch_closed (i : Fin m) : IsClosedEmbedding (F.patch i) := by
  have := F.separated
  exact (F.attach.emb_right.continuous.comp
    (continuous_const.prodMk continuous_id)).isClosedEmbedding fun _ _ he =>
    (Prod.mk.inj (F.attach.right_inj he)).2

theorem cocore_closed (i : Fin m) : IsClosedEmbedding (F.cocore i) := by
  have := F.separated
  exact ((F.patch_closed i).continuous.comp
    (continuous_const.prodMk continuous_id)).isClosedEmbedding fun _ _ he =>
    (Prod.mk.inj ((F.patch_closed i).injective he)).2

theorem patch_disjoint {i j : Fin m} (h : i ≠ j) :
    Disjoint (range (F.patch i)) (range (F.patch j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
  exact h (Prod.mk.inj (F.attach.right_inj hv.symm)).1

theorem distinct {i j : Fin m} (h : i ≠ j) :
    Disjoint (range (F.cocore i)) (range (F.cocore j)) :=
  (F.patch_disjoint h).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)

theorem parametrized (i : Fin m) (v : Round 2) :
    F.cocore i (rim v) = F.boundary (SphereLink.component L i v) :=
  (F.boundary_on_tubes (i,center ℂ,v)).symm

theorem on_old (p : Handles m) :
    F.attach.right p ∈ range F.attach.left ↔ ‖p.2.1.val‖ = 1 := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨w,_,rfl⟩ := F.attach.meet.mp hx
    exact skin_norm w.2.1
  rcases p with ⟨i,z,v⟩
  intro h
  obtain ⟨u,rfl⟩ := (on_rim z).mpr h
  exact ⟨_,F.attach.glue (i,u,v)⟩

theorem normal_boundary (i : Fin m) (z : D2) (hz : ‖z.val‖ < 1) (v : D3) :
    F.patch i (z,v) ∈ range F.boundary ↔ ‖v.val‖ = 1 := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := (sphere_four L).surjective x
    rcases (original L).cases a with ⟨x,rfl⟩|⟨y,rfl⟩
    · change F.boundary x.val = F.patch i (z,v) at hx
      rw [F.boundary_on_outside] at hx
      exact False.elim (hz.ne ((F.on_old (i,z,v)).mp ⟨F.edge x,hx⟩))
    change F.boundary (tubes L y) = F.patch i (z,v) at hx
    rw [F.boundary_on_tubes] at hx
    have he : rim y.2.2 = v := (Prod.mk.inj (Prod.mk.inj (F.attach.right_inj hx)).2).2
    exact (on_rim _).mp ⟨_,he⟩
  intro h
  obtain ⟨u,rfl⟩ := (on_rim v).mpr h
  exact ⟨_,F.boundary_on_tubes (i,z,u)⟩

theorem proper (i : Fin m) (v : D3) :
    F.cocore i v ∈ range F.boundary ↔ ‖v.val‖ = 1 :=
  F.normal_boundary i (center ℂ) (by change ‖(0:ℂ)‖ < 1; simp) v

end Filling

end Slicing

end Parafree.Pro.Homology.Transport

end

