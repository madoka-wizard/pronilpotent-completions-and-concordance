module

public import Parafree.HmlHandleCoordinates

/-!
# Gluing a disk times a sphere along the common radial collar
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Metric

namespace Handle

variable {E N X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N]

def plug (z : Skin E × Width × Skin N) : Disk E × Skin N :=
  (inward (z.2.1,z.1),z.2.2)

theorem plug_continuous : Continuous (plug (E := E) (N := N)) :=
  (inward_continuous.comp (continuous_snd.fst.prodMk
    continuous_fst)).prodMk continuous_snd.snd

theorem plug_inj : Function.Injective (plug (E := E) (N := N)) := by
  rintro ⟨x,r,u⟩ ⟨y,s,v⟩ he
  obtain ⟨h,k⟩ := Prod.mk.inj he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (inward_inj h)
  exact Prod.ext h₂ (Prod.ext h₁ k)

theorem near_plug (z : Skin E × Width × Skin N) (hz : 1 < z.2.1.val) :
    range plug ∈ 𝓝 (plug z) := by
  have ht : 1 < ‖(plug z).1.val‖ := by
    change 1 < ‖(inward (z.2.1,z.1)).val‖
    rw [inward_norm]
    exact hz
  apply mem_of_superset ((isOpen_lt continuous_const
    (continuous_subtype_val.comp continuous_fst).norm).mem_nhds ht)
  rintro ⟨x,y⟩ hx
  obtain ⟨⟨r,u⟩,he⟩ := inward_range x (le_of_lt hx)
  exact ⟨(u,r,y),Prod.ext he rfl⟩

variable [NormedSpace ℝ N] [ProperSpace E] [ProperSpace N] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (f : Chart E N X)

omit [NormedSpace ℝ E] [NormedSpace ℝ N] in
theorem compact_cut : CompactSpace ↥(U f ∩ V f) :=
  isCompact_iff_compactSpace.mp ((f.closed_outside (radii N)).inter
    (f.closed_block (radii N).large ())).isCompact

def seam : Seam ↥(U f) (Disk E × Skin N) ↥(U f ∩ V f) := by
  have := compact_cut f
  let i : ↥(U f ∩ V f) → ↥(U f) := inclusion inter_subset_left
  exact {
    a := i
    b := plug ∘ outer f
    ha := (continuous_inclusion inter_subset_left).isClosedEmbedding (inclusion_injective _)
    hb := (plug_continuous.comp (outer f).continuous).isClosedEmbedding
      (plug_inj.comp (outer f).injective)
    cover := fun w => by
      rcases lt_or_ge (outer f w).2.1.val (3/2) with h | h
      · left
        have hv := outer_near f w (by linarith)
        have hw : (Subtype.val : ↥(U f) → X) ⁻¹' V f ∈ 𝓝 (i w) :=
          continuous_subtype_val.continuousAt.preimage_mem_nhds (show V f ∈ 𝓝 (i w).val from hv)
        unfold i
        rw [range_inclusion]
        exact inter_mem (mem_of_superset univ_mem fun y _ => y.property)
          hw
      right
      rw [range_comp,(outer f).surjective.range_eq,image_univ]
      exact near_plug (outer f w) (by linarith) }

end Handle

end Parafree.Pro.Homology.Transport

end

