module

public import Parafree.HmlCircleNormal

/-!
# An intrinsic longitude criterion in the actual exterior, independent of diagrams
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised Orr

namespace CircleLink

open Handle Slicing

variable {m : ℕ} (L : CircleLink m)

/-- Every component has a parallel of longitudinal degree one which
vanishes on every finite nilpotent stage. Base points are arbitrary. -/
def Deep : Prop :=
  ∀ (i : Fin m) (x : Torus), ∃ a : FundamentalGroup Torus x,
    FundamentalGroup.map (fstMap MeridianCircle LoopSphere) x a =
      generator (windingNumber x.1) ∧
    FundamentalGroup.map ((disks L).wall i) x a ∈ Revised.residual _

theorem deep_hbl (h : HomologyBoundary L) : Deep L := by
  obtain ⟨o,u,hu⟩ := h
  intro i x
  obtain ⟨r⟩ := routes L o (fun _ => x)
  let j := meridianMap L o (fun _ => x) r
  let b := read ((disks L).wall i) x (r i)
  have he : j (FreeGroup.of i) = b (around x) := meridian_apply L o _ r i
  have hc : Commute (j (FreeGroup.of i)) (b (along x)) := by
    rw [he]
    exact (commute x).map b
  obtain ⟨k,hk⟩ := corrected_parallel j (full L o _ r) u hu i _ hc
  rw [he,← map_zpow,← map_mul] at hk
  exact ⟨_,parallel_degree x k,(residual_equiv (shift (r i)) _).mpr hk⟩

end CircleLink

end Parafree.Pro.Homology.Transport

end

