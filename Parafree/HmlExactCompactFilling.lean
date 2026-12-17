module

public import Parafree.HmlRelationKernel

/-!
# A compact filling of zero surgery inducing exactly the required quotient
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing


open Relations Revised

variable {m : ℕ} (L : SphereLink m) (o : Outside L)

theorem choose_relations :
    ∃ (k : ℕ) (a : Fin k → Path o o),
      Subgroup.normalClosure (range (cls ∘ a)) = Revised.residual (FundamentalGroup (Outside L) o) := by
  have := outside_compact L
  have : PathConnectedSpace (Outside L) :=
    isPathConnected_iff_pathConnectedSpace.mp (SphereLink.connected L)
  have : Group.IsFinitelyPresented (red (FundamentalGroup (Outside L) o)) :=
    (SphereLink.fill L o).cochran.2.2.1
  obtain ⟨k,a,he⟩ := enumerate_kernel o (SphereLink.local_basis L)
    (reduceGroup _) (QuotientGroup.mk'_surjective _)
  exact ⟨k,a,he.trans (QuotientGroup.ker_mk' _)⟩

theorem zero_separated : T2Space (Zero L) := (surgery L).hausdorff
theorem zero_compact : CompactSpace (Zero L) := by
  have := outside_compact L
  unfold Zero Gluing.Space
  infer_instance

attribute [local instance] zero_separated zero_compact zero_path

variable {k : ℕ} (a : Fin k → Path o o)

def lifted (i : Fin k) := (a i).map (zeroIn (L := L)).continuous

abbrev Body := (disks (lifted L o a)).Space

def canonical : Filling L (Body L o a) :=
  ⟨includeOld (lifted L o a),embedded _⟩

theorem body_compact : CompactSpace (Body L o a) := by
  unfold Body Attachment.Space Gluing.Space
  infer_instance

theorem body_separated : T2Space (Body L o a) := (disks (lifted L o a)).weld.hausdorff

theorem body_path : PathConnectedSpace (Body L o a) := Relations.connected _

theorem factors (h : Subgroup.normalClosure (range (cls ∘ a)) =
    Revised.residual (FundamentalGroup (Outside L) o)) :
    let b := (canonical L o a).edge
    ∃ π : FundamentalGroup (Body L o a) (b o) →* red (FundamentalGroup (Outside L) o),
      π.comp (FundamentalGroup.map b o) = reduceGroup _ := by
  have := outside_compact L
  have : PathConnectedSpace (Outside L) :=
    isPathConnected_iff_pathConnectedSpace.mp (SphereLink.connected L)
  obtain ⟨s⟩ := (SphereLink.local_basis L).charts.short
  let q := reduceGroup (FundamentalGroup (Outside L) o)
  let f := fun x y => q (s.universal o x y)
  have hf : Flat univ f := (s.flat o).map q
  have ht (p : Path o o) : Travels f p (q (cls p))⁻¹ := by
    rw [← map_inv]
    exact (s.travels o p).map q
  obtain ⟨w,hw,he⟩ := zero_flat L hf
  have hv (i) : Travels w (lifted L o a i) 1 := by
    have hk : q (cls (a i)) = 1 := (QuotientGroup.eq_one_iff _).mpr
      (h ▸ (show cls (a i) ∈ Subgroup.normalClosure (range (cls ∘ a))
        from Subgroup.subset_normalClosure (mem_range_self i)))
    have ht' := ht (a i)
    rw [hk,inv_one,← show (fun x y => w (zeroIn x) (zeroIn y)) = f
      from funext fun x => funext (he x)] at ht'
    exact ht'
  obtain ⟨v,hv',he'⟩ := Relations.lift _ hw hv
  exact recognize_map _ o q hv' (fun x y => (he' (zeroIn x) (zeroIn y)).trans (he x y)) ht

end Slicing

end Parafree.Pro.Homology.Transport

end

