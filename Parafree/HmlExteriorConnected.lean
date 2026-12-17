module

public import Parafree.HmlNeighborhoods

/-!
# Path connectedness after removing tubes with connected rims
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X α : Type} [TopologicalSpace X] {U V : Set X}

theorem Charts.joined_near (h : Charts ↥U) {x : X} (hu : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, y ∈ U ∧ JoinedIn U x y := by
  let z : ↥U := ⟨x,mem_of_mem_nhds hu⟩
  obtain ⟨O,hO,_,hp⟩ := h.paths z univ univ_mem
  have hm : Subtype.val '' O ∈ 𝓝 x := by
    rw [← nhdsWithin_eq_nhds.mpr hu,← map_nhds_subtype_val z]
    exact image_mem_map hO
  filter_upwards [hm] with y hy
  obtain ⟨w,hw,rfl⟩ := hy
  exact ⟨w.property,((hp.joinedIn z (mem_of_mem_nhds hO) w hw).map continuous_subtype_val).mono
    (by rintro _ ⟨v,_,rfl⟩; exact v.property)⟩

theorem Parts.exterior_path [ConnectedSpace X] (p : Parts V α)
    (cover : ∀ x : X, U ∈ 𝓝 x ∨ V ∈ 𝓝 x) (h : Charts ↥U)
    (rim : ∀ i, IsPathConnected (p.part i ∩ U)) : IsPathConnected U := by
  have hne : U.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    rcases cover x with hu | hv
    · exact ⟨x,mem_of_mem_nhds hu⟩
    obtain ⟨i,_⟩ := p.cover x (mem_of_mem_nhds hv)
    obtain ⟨y,hy⟩ := (rim i).nonempty
    exact ⟨y,hy.2⟩
  obtain ⟨a,ha⟩ := hne
  let meets (i : α) := ∃ z ∈ p.part i ∩ U, JoinedIn U a z
  let S := {x | (x ∈ U ∧ JoinedIn U a x) ∨ ∃ i, x ∈ p.part i ∧ meets i}
  have hu {x} (hx : x ∈ U) : x ∈ S ↔ JoinedIn U a x := by
    refine ⟨?_,fun hx' => Or.inl ⟨hx,hx'⟩⟩
    rintro (⟨_,he⟩ | ⟨i,hi,z,hz,he⟩)
    · exact he
    exact he.trans (((rim i).joinedIn z hz x ⟨hi,hx⟩).mono inter_subset_right)
  have hp {i x} (hx : x ∈ p.part i) : x ∈ S ↔ meets i := by
    refine ⟨?_,fun hi => Or.inr ⟨i,hx,hi⟩⟩
    rintro (⟨h',he⟩ | ⟨j,hj,he⟩)
    · exact ⟨x,⟨hx,h'⟩,he⟩
    rwa [p.unique hx hj]
  have stable (x : X) : ∀ᶠ y in 𝓝 x, y ∈ S ↔ x ∈ S := by
    rcases cover x with hv | hv
    · filter_upwards [h.joined_near hv] with y hy
      rw [hu hy.1,hu (mem_of_mem_nhds hv)]
      exact ⟨fun he => he.trans hy.2.symm,fun he => he.trans hy.2⟩
    obtain ⟨i,hi⟩ := p.cover _ (mem_of_mem_nhds hv)
    have hm := p.near i x hi
    rw [nhdsWithin_eq_nhds.mpr hv] at hm
    filter_upwards [hm] with y hy
    exact (hp hy).trans (hp hi).symm
  have hc : IsClopen S := by
    constructor
    swap
    · exact isOpen_iff_mem_nhds.mpr fun x hx => (stable x).mono fun _ he => he.mpr hx
    exact isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
      (stable x).mono fun _ he => mt he.mp hx)
  have hall := hc.eq_univ ⟨a,(hu ha).mpr (JoinedIn.refl ha)⟩
  exact ⟨a,ha,fun y hy => (hu hy).mp (hall.symm ▸ mem_univ y)⟩

end Parafree.Pro.Homology.Transport

end

