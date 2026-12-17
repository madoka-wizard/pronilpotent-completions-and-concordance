module

public import Parafree.HmlWallLift

/-!
# Killing every meridian forces a representation of the exterior to be trivial
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised Orr

namespace CircleLink

open Handle Slicing

variable {m : ℕ} (L : CircleLink m) (o : Exterior L) (x : Fin m → Torus)
    (r : ∀ i, Path ((disks L).wall i (x i)) o)

def meridians (i : Fin m) : FundamentalGroup (Exterior L) o :=
  read ((disks L).wall i) (x i) (r i) (around (x i))

def meridianMap : FreeGroup (Fin m) →* FundamentalGroup (Exterior L) o :=
  FreeGroup.lift (meridians L o x r)

theorem meridian_apply (i : Fin m) :
    meridianMap L o x r (FreeGroup.of i) = meridians L o x r i := FreeGroup.lift_apply_of

theorem kills {G : Type} [Group G] (q : FundamentalGroup (Exterior L) o →* G)
    (h : ∀ i, q (meridians L o x r i) = 1) : q = 1 := by
  have := compact L
  have := path L
  obtain ⟨s⟩ := (charts L).charts.short
  have hf := (s.flat o).map q
  have hq (p : Path o o) : Travels (fun a b => q (s.universal o a b)) p (q (cls p))⁻¹ := by
    rw [← map_inv]
    exact (s.travels o p).map q
  obtain ⟨w,hw,he⟩ := (disks L).extend_flat hf (fun i =>
    solid hf hq _ _ (r i) (h i))
  obtain ⟨ψ,hψ⟩ := recognize_map (disks L).into o q hw he hq
  have : SimplyConnectedSpace (Round 3) := round_simple 1
  have ht := simple_homeo (sphere_three L)
  apply MonoidHom.ext
  intro a
  have ha := DFunLike.congr_fun hψ a
  rw [MonoidHom.comp_apply,(simple_pi (disks L).Space ((disks L).into o)).elim (FundamentalGroup.map (disks L).into o a) 1,map_one] at ha
  exact ha.symm

end CircleLink

end Parafree.Pro.Homology.Transport

end

