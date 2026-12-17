module

public import Parafree.HmlGeometricInput

/-!
# Local contractibility in charts and products
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S T : Set X}

theorem product_contractible [ContractibleSpace X] [ContractibleSpace Y] :
    ContractibleSpace (X × Y) := by
  obtain ⟨x,⟨H⟩⟩ := id_nullhomotopic X
  obtain ⟨y,⟨K⟩⟩ := id_nullhomotopic Y
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨(x,y),⟨H.prodMap K⟩⟩

theorem simple_of_trivial [PathConnectedSpace X] (h : TrivialPi X) :
    SimplyConnectedSpace X := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance,fun x p => ?_⟩
  exact Path.Homotopic.Quotient.eq.mp ((h x).elim (cls p) (cls (Path.refl x)))

theorem product_simple [SimplyConnectedSpace X] [SimplyConnectedSpace Y] :
    SimplyConnectedSpace (X × Y) :=
  simple_of_trivial (trivial_product (Homeomorph.refl _) (simple_pi X) (simple_pi Y))

theorem simple_homeo [SimplyConnectedSpace Y] (e : X ≃ₜ Y) : SimplyConnectedSpace X := by
  have := e.symm.surjective.pathConnectedSpace e.symm.continuous
  exact simple_of_trivial fun x => ⟨fun _ _ => (homeo_pi e x).1 ((simple_pi Y _).elim _ _)⟩

def BasisAt (x : X) : Prop :=
  ∀ O ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ O ∧ ContractibleSpace ↥W

theorem LocalBasis.push (h : LocalBasis X) {f : X → Y} (e : IsEmbedding f)
    (x : X) (hr : range f ∈ 𝓝 (f x)) : BasisAt (f x) := by
  intro O hO
  obtain ⟨W,hW,hs,hc⟩ := h x _ (e.continuous.continuousAt.preimage_mem_nhds hO)
  refine ⟨f '' W,?_,image_subset_iff.mpr hs,(e.homeomorphImage W).symm.contractibleSpace⟩
  rw [← nhdsWithin_eq_nhds.mpr hr,← e.map_nhds_eq]
  exact image_mem_map hW

theorem LocalBasis.homeo (h : LocalBasis Y) (e : X ≃ₜ Y) : LocalBasis X := by
  intro x
  obtain ⟨y,rfl⟩ := e.symm.surjective x
  exact h.push e.symm.isEmbedding y (by rw [e.symm.surjective.range_eq]; exact univ_mem)

theorem LocalBasis.prod (h : LocalBasis X) (k : LocalBasis Y) : LocalBasis (X × Y) := by
  rintro ⟨x,y⟩ O hO
  obtain ⟨U,hU,V,hV,hs⟩ := mem_nhds_prod_iff.mp hO
  obtain ⟨A,hA,ha,hc⟩ := h x U hU
  obtain ⟨B,hB,hb,hd⟩ := k y V hV
  have : ContractibleSpace (↥A × ↥B) := product_contractible
  exact ⟨A ×ˢ B,mem_nhds_prod_iff.mpr ⟨A,hA,B,hB,Subset.rfl⟩,
    (Set.prod_mono ha hb).trans hs,(Homeomorph.Set.prod A B).contractibleSpace⟩

theorem LocalBasis.at_set (h : LocalBasis ↥S) {x : X} (hs : S ∈ 𝓝 x) : BasisAt x :=
  h.push (f := Subtype.val) IsEmbedding.subtypeVal ⟨x,mem_of_mem_nhds hs⟩
    (by rw [Subtype.range_val]; exact hs)

theorem LocalBasis.restrict (h : LocalBasis X) (x : S) (hs : S ∈ 𝓝 x.val) :
    BasisAt x := by
  intro O hO
  have ht : Subtype.val '' O ∈ 𝓝 x.val := by
    rw [← nhdsWithin_eq_nhds.mpr hs,← map_nhds_subtype_val]
    exact image_mem_map hO
  obtain ⟨A,hA,ha,hc⟩ := h x.val _ ht
  let B := (Subtype.val : ↥S → X) ⁻¹' A
  have he : Subtype.val '' B = A := by
    unfold B
    rw [image_preimage_eq_of_subset]
    exact ha.trans (image_subset_range _ _)
  have e := (IsEmbedding.subtypeVal.homeomorphImage B).trans (Homeomorph.setCongr he)
  refine ⟨B,continuous_subtype_val.continuousAt.preimage_mem_nhds hA,?_,e.contractibleSpace⟩
  intro y hy
  obtain ⟨z,hz,hzy⟩ := ha hy
  exact (Subtype.ext hzy : z = y) ▸ hz

theorem LocalBasis.overlap (h : LocalBasis ↥(T ∩ S)) (x : S) (ht : T ∈ 𝓝 x.val) :
    BasisAt x := by
  let i : ↥(T ∩ S) → ↥S := inclusion inter_subset_right
  have hm : range i ∈ 𝓝 x := by
    unfold i
    rw [range_inclusion]
    exact inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds ht)
      (mem_of_superset univ_mem fun y _ => y.property)
  exact h.push (IsEmbedding.inclusion inter_subset_right)
    ⟨x.val,mem_of_mem_nhds ht,x.property⟩ hm

end Parafree.Pro.Homology.Transport

end

