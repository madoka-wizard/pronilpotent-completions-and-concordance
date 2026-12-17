module

public import Parafree.HmlExteriorConnected

/-!
# Disjoint open normal coordinates and two choices of tubular radius
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X S N α : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace N]

/-- An open normal chart around each component. The core is obtained
by fixing the normal coordinate at the origin. -/
structure Framing (α S N X : Type) [TopologicalSpace S] [TopologicalSpace N]
    [TopologicalSpace X] where
  e : α → N × S → X
  chart (i) : IsOpenEmbedding (e i)
  separate {i j z w} : e i z = e j w → i = j

/-- Two nested neighborhoods with a closed buffer between the radii. -/
structure Radii (N : Type) [TopologicalSpace N] where
  hole : Set N
  buffer : Set N
  disk : Set N
  small : IsOpen hole
  middle : IsCompact buffer
  large : IsCompact disk
  nested : hole ⊆ buffer
  inside : buffer ⊆ interior disk

namespace Framing

variable (f : Framing α S N X) (r : Radii N)

def block (A : Set N) (i : α) := f.e i '' (A ×ˢ univ)

def outside := (⋃ i, f.block r.hole i)ᶜ

def total := ⋃ i, f.block r.disk i

theorem unique {A B : Set N} {x : X} {i j : α}
    (h : x ∈ f.block A i) (k : x ∈ f.block B j) : i = j := by
  obtain ⟨z,_,hz⟩ := h
  obtain ⟨w,_,hw⟩ := k
  exact f.separate (hz.trans hw.symm)

theorem in_outside (i : α) (z : N × S) :
    f.e i z ∈ f.outside r ↔ z.1 ∉ r.hole := by
  constructor
  · exact fun he hz => he (mem_iUnion.mpr ⟨i,z,⟨hz,mem_univ _⟩,rfl⟩)
  intro hn hx
  obtain ⟨j,w,hw,h⟩ := mem_iUnion.mp hx
  obtain rfl := f.separate h
  exact hn ((f.chart _).injective h ▸ hw.1)

theorem cut_block (i : α) :
    f.block r.disk i ∩ f.outside r = f.block (r.disk \ r.hole) i := by
  ext x
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,hx⟩
    exact ⟨z,⟨⟨hz.1,(f.in_outside r i z).mp hx⟩,hz.2⟩,rfl⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨⟨z,⟨hz.1.1,hz.2⟩,rfl⟩,(f.in_outside r i z).mpr hz.1.2⟩

def blockHomeo (A : Set N) (i : α) : ↥(f.block A i) ≃ₜ ↥A × S :=
  ((f.chart i).isEmbedding.homeomorphImage (A ×ˢ univ)).symm.trans
    ((Homeomorph.Set.prod A univ).trans
      ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ S)))

def rimHomeo (i : α) : ↥(f.block r.disk i ∩ f.outside r) ≃ₜ ↥(r.disk \ r.hole) × S :=
  (Homeomorph.setCongr (f.cut_block r i)).trans (f.blockHomeo _ i)

theorem closed_outside : IsClosed (f.outside r) :=
  (isOpen_iUnion fun i => (f.chart i).isOpenMap _ (r.small.prod isOpen_univ)).isClosed_compl

variable [CompactSpace S] [T2Space X] [Finite α]

omit [Finite α] in
theorem closed_block {A : Set N} (ha : IsCompact A) (i : α) : IsClosed (f.block A i) :=
  ((ha.prod isCompact_univ).image (f.chart i).continuous).isClosed

theorem closed_total : IsClosed (f.total r) :=
  isClosed_iUnion_of_finite (f.closed_block r.large)

theorem near_block (x : X) :
    f.outside r ∈ 𝓝 x ∨ ∃ i, f.block r.disk i ∈ 𝓝 x := by
  by_cases hx : x ∈ ⋃ i, f.block r.buffer i
  · obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
    refine Or.inr ⟨i,(f.chart i).isOpenMap.image_mem_nhds ?_⟩
    exact mem_nhds_prod_iff.mpr ⟨r.disk,mem_interior_iff_mem_nhds.mp (r.inside hz.1),
      univ,univ_mem,Subset.rfl⟩
  left
  apply mem_of_superset ((isClosed_iUnion_of_finite
    (f.closed_block r.middle)).isOpen_compl.mem_nhds hx)
  apply compl_subset_compl.mpr
  exact iUnion_mono fun i => image_mono (Set.prod_mono r.nested Subset.rfl)

theorem cover (x : X) : f.outside r ∈ 𝓝 x ∨ f.total r ∈ 𝓝 x := by
  rcases f.near_block r x with h | ⟨i,h⟩
  · exact Or.inl h
  exact Or.inr (mem_of_superset h (subset_iUnion _ i))

def pieces : Parts (f.total r) α where
  part := f.block r.disk
  sub i := subset_iUnion _ i
  cover _ hx := mem_iUnion.mp hx
  unique := f.unique
  near i x hx := by
    let D := ⋃ j ∈ ({i}ᶜ : Set α), f.block r.disk j
    have hc : IsClosed D := (Set.toFinite _).isClosed_biUnion fun j _ => f.closed_block r.large j
    have hd : x ∉ D := by
      intro h
      obtain ⟨j,hj,h'⟩ := mem_iUnion₂.mp h
      exact hj (f.unique h' hx)
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Dᶜ,hc.isOpen_compl.mem_nhds hd,?_⟩
    rintro y ⟨hy,h⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases he : j = i
    · exact he ▸ hj
    exact False.elim (hy (mem_iUnion₂.mpr ⟨j,he,hj⟩))

theorem local_outside (hx : LocalBasis X) (hs : LocalBasis S)
    (hn : LocalBasis ↥(r.disk \ r.hole)) : LocalBasis ↥(f.outside r) := by
  intro x
  rcases f.near_block r x.val with h | ⟨i,h⟩
  · exact hx.restrict x h
  exact ((hn.prod hs).homeo (f.rimHomeo r i)).overlap x h

end Framing

end Parafree.Pro.Homology.Transport

end

