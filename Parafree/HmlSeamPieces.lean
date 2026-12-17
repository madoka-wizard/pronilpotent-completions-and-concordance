module

public import Parafree.HmlSeamQuotient

/-!
# Cover, local bases and fundamental group inputs on the glued space
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

namespace Seam

variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (d : Seam A B C)

abbrev L := range d.left
abbrev R := range d.right

def lhomeo : A ≃ₜ ↥d.L := d.emb_left.isEmbedding.toHomeomorph
def rhomeo : B ≃ₜ ↥d.R := d.emb_right.isEmbedding.toHomeomorph

def join (z : C) : ↥(d.L ∩ d.R) :=
  ⟨d.left (d.a z),mem_range_self _,d.b z,(d.glue z).symm⟩

theorem join_inj : Function.Injective d.join := by
  intro z w h
  exact d.ha.injective (d.left_inj (congrArg Subtype.val h))

theorem join_surj : Function.Surjective d.join := by
  rintro ⟨x,⟨u,rfl⟩,v,hv⟩
  obtain ⟨z,rfl,rfl⟩ := d.meet.mp hv.symm
  exact ⟨z,rfl⟩

def joined [CompactSpace C] [T2Space A] [T2Space B] : C ≃ₜ ↥(d.L ∩ d.R) := by
  have := d.hausdorff
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective d.join ⟨d.join_inj,d.join_surj⟩)
    ((d.emb_left.continuous.comp d.ha.continuous).subtype_mk _)

theorem interior_cover (x : d.Space) : d.L ∈ 𝓝 x ∨ d.R ∈ 𝓝 x := by
  by_cases hl : x ∈ d.L
  · by_cases hr : x ∈ d.R
    · obtain ⟨z,hz⟩ := d.join_surj ⟨x,hl,hr⟩
      have he : d.left (d.a z) = x := congrArg Subtype.val hz
      rcases d.cover z with ha | hb
      · right
        have h : x ∉ d.left '' (interior (range d.a))ᶜ := by
          rintro ⟨v,hv,he'⟩
          exact hv ((d.left_inj (he.trans he'.symm)) ▸ mem_interior_iff_mem_nhds.mpr ha)
        apply mem_of_superset ((d.emb_left.isClosedMap _
          isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds h)
        intro y hy
        rcases d.cases y with ⟨u,rfl⟩ | k
        · have hu : u ∈ interior (range d.a) :=
            Classical.byContradiction fun hu => hy ⟨u,hu,rfl⟩
          obtain ⟨w,rfl⟩ := interior_subset hu
          exact ⟨d.b w,(d.glue w).symm⟩
        exact k
      left
      have h : x ∉ d.right '' (interior (range d.b))ᶜ := by
        rintro ⟨v,hv,he'⟩
        have h' := d.right_inj ((d.glue z).symm.trans (he.trans he'.symm))
        exact hv (h' ▸ mem_interior_iff_mem_nhds.mpr hb)
      apply mem_of_superset ((d.emb_right.isClosedMap _
        isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds h)
      intro y hy
      rcases d.cases y with k | ⟨u,rfl⟩
      · exact k
      have hu : u ∈ interior (range d.b) := Classical.byContradiction fun hu => hy ⟨u,hu,rfl⟩
      obtain ⟨w,rfl⟩ := interior_subset hu
      exact ⟨d.a w,d.glue w⟩
    exact Or.inl (mem_of_superset (d.emb_right.isClosed_range.isOpen_compl.mem_nhds hr)
      fun y hy => (d.cases y).resolve_right hy)
  exact Or.inr (mem_of_superset (d.emb_left.isClosed_range.isOpen_compl.mem_nhds hl)
    fun y hy => (d.cases y).resolve_left hy)

theorem basis (ha : LocalBasis A) (hb : LocalBasis B) : LocalBasis d.Space := by
  intro x
  rcases d.interior_cover x with hl | hr
  · exact (ha.homeo d.lhomeo.symm).at_set hl
  exact (hb.homeo d.rhomeo.symm).at_set hr

theorem pieces [CompactSpace C] [T2Space A] [T2Space B]
    [PathConnectedSpace A] [PathConnectedSpace B] [PathConnectedSpace C]
    (ha : LocalBasis A) (hb : LocalBasis B) (hc : LocalBasis C) : Pieces d.L d.R := by
  exact {
    left := d.emb_left.isClosed_range
    right := d.emb_right.isClosed_range
    cover := d.interior_cover
    pathU := isPathConnected_iff_pathConnectedSpace.mpr
      (d.lhomeo.surjective.pathConnectedSpace d.lhomeo.continuous)
    pathV := isPathConnected_iff_pathConnectedSpace.mpr
      (d.rhomeo.surjective.pathConnectedSpace d.rhomeo.continuous)
    pathW := isPathConnected_iff_pathConnectedSpace.mpr
      (d.joined.surjective.pathConnectedSpace d.joined.continuous)
    chartU := (ha.homeo d.lhomeo.symm).charts
    chartV := (hb.homeo d.rhomeo.symm).charts
    chartW := (hc.homeo d.joined.symm).charts
    chartX := (d.basis ha hb).charts }

end Seam

end Parafree.Pro.Homology.Transport

end

