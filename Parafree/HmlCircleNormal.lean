module

public import Parafree.HmlCircleMeridians

/-!
# Normal generation and free quotients of actual link groups in the three-sphere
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

theorem normal : Subgroup.normalClosure (range (meridians L o x r)) = ⊤ := by
  let N := Subgroup.normalClosure (range (meridians L o x r))
  have h := kills L o x r (QuotientGroup.mk' N) fun i =>
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (mem_range_self i))
  exact top_unique fun a _ => (QuotientGroup.eq_one_iff _).mp (DFunLike.congr_fun h a)

theorem full : Acyclic.Full (meridianMap L o x r) := by
  let a := Abelianization.of.comp (meridianMap L o x r)
  let k := (QuotientGroup.mk' a.range).comp Abelianization.of
  have h : k = 1 := kills L o x r k fun i =>
    (QuotientGroup.eq_one_iff _).mpr ⟨FreeGroup.of i,
      congrArg Abelianization.of (meridian_apply L o x r i)⟩
  exact fun b => (QuotientGroup.eq_one_iff _).mp (DFunLike.congr_fun h b)

def HomologyBoundary : Prop :=
  ∃ (p : Exterior L) (q : FundamentalGroup (Exterior L) p →* FreeGroup (Fin m)),
    Function.Surjective q

theorem routes : Nonempty (∀ i, Path ((disks L).wall i (x i)) o) := by
  have := path L
  exact ⟨fun i => PathConnectedSpace.somePath _ _⟩

theorem hbl_group (q : FundamentalGroup (Exterior L) o →* FreeGroup (Fin m))
    (hq : Function.Surjective q) :
    q.ker = Revised.residual _ ∧ Stages q := by
  let z : LoopSphere := ⟨1,mem_sphere_zero_iff_norm.mpr norm_one⟩
  obtain ⟨p⟩ := routes L o (fun _ => (0,z))
  have h := full L o _ p
  exact ⟨free_kernel _ h q hq,free_stages _ h q hq⟩

end CircleLink

end Parafree.Pro.Homology.Transport

end

