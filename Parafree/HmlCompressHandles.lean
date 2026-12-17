module

public import Parafree.HmlDiskExpansion

/-!
# Expanding the normal disks through the glued space while fixing the closed exterior
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

variable {m : ℕ} {L : SphereLink m} {X : Type} [TopologicalSpace X] [T2Space X]

open Radial

namespace Filling

variable (F : Filling L X)


def motion : C(Handles m × I,F.Total) :=
  ⟨fun z => F.patch z.1.1 (expand z.1.2.1 z.2,z.1.2.2),
   F.attach.emb_right.continuous.comp (continuous_fst.fst.prodMk
    ((expand_continuous.comp (continuous_fst.snd.fst.prodMk continuous_snd)).prodMk
      continuous_fst.snd.snd))⟩

def stationary : C(X × I,F.Total) :=
  ⟨fun z => F.attach.left z.1,F.attach.emb_left.continuous.comp continuous_fst⟩

def stretch : C(F.Total,C(I,F.Total)) :=
  F.attach.desc F.stationary.curry F.motion.curry F.stationary.curry.continuous
    F.motion.curry.continuous (fun c => by
      apply ContinuousMap.ext
      intro t
      change F.attach.left (F.attach.a c) = F.attach.right (c.1,expand (rim c.2.1) t,c.2.2)
      rw [fix_edge]
      exact F.attach.glue c)

theorem start (y : F.Total) : F.stretch y 0 = y := by
  rcases F.attach.cases y with ⟨x,rfl⟩|⟨⟨i,z,v⟩,rfl⟩
  · rfl
  change F.attach.right (i,expand z 0,v) = _
  rw [at_start]

theorem neighborhood (x : F.Total) :
    ∃ U ∈ 𝓝 x, MapsTo (fun y => F.stretch y 1) U (range F.attach.left) ∨
      ∃ i, MapsTo (fun y => F.stretch y 1) U (range (F.patch i)) := by
  by_cases h : x ∈ F.exterior
  · let C : Set (Handles m) := {p | ‖p.2.1.val‖ ≤ 1/2}
    have hh : IsClosed C := isClosed_le (continuous_subtype_val.comp continuous_snd.fst).norm
      continuous_const
    rw [F.exterior_eq] at h
    have hn : x ∉ F.attach.right '' C := by
      rintro ⟨p,hp,rfl⟩
      have he := (F.on_old p).mp h
      change ‖p.2.1.val‖ ≤ 1/2 at hp
      linarith
    refine ⟨_,(F.attach.emb_right.isClosedMap _ hh).isOpen_compl.mem_nhds hn,Or.inl ?_⟩
    intro y hy
    rcases F.attach.cases y with ⟨a,rfl⟩ | ⟨⟨i,z,v⟩,rfl⟩
    · exact ⟨a,rfl⟩
    have hz : 1/2 ≤ ‖z.val‖ := le_of_not_ge fun k => hy ⟨(i,z,v),k,rfl⟩
    exact (F.on_old (i,expand z 1,v)).mpr (expand_end z hz)
  obtain ⟨i,hi⟩ := mem_iUnion.mp (not_not.mp h)
  refine ⟨_,(F.chart_open i).isOpen_range.mem_nhds hi,Or.inr ⟨i,?_⟩⟩
  rintro _ ⟨⟨z,v⟩,rfl⟩
  exact ⟨(expand (inclusion ball_subset_closedBall z) 1,v),rfl⟩

end Filling

end Slicing

end Parafree.Pro.Homology.Transport

end

