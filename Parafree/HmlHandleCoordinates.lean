module

public import Parafree.HmlSurgeryRadii

/-!
# The two pieces before surgery and their common collar
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Metric

namespace Handle

abbrev Chart (E N X : Type) [NormedAddCommGroup E] [TopologicalSpace N] [TopologicalSpace X] :=
  Framing Unit (Skin E) N X

variable {E N X : Type} [NormedAddCommGroup E] [NormedAddCommGroup N]
    [ProperSpace N] [TopologicalSpace X] (f : Chart E N X)

abbrev U := f.outside (radii N)
abbrev V := f.block (radii N).disk ()

def inner : ↥(V f) ≃ₜ Skin E × Disk N :=
  (f.blockHomeo (radii N).disk ()).trans (Homeomorph.prodComm _ _)

theorem inner_val (x : Skin E × Disk N) :
    ((inner f).symm x).val = f.e () (x.2.val,x.1) := rfl

variable [NormedSpace ℝ N]

def outer : ↥(U f ∩ V f) ≃ₜ Skin E × Width × Skin N :=
  (Homeomorph.setCongr (inter_comm (U f) (V f))).trans
    ((f.rimHomeo (radii N) ()).trans ((Homeomorph.prodComm _ _).trans
      ((Homeomorph.refl _).prodCongr shell)))

theorem outer_val (x : Skin E × Width × Skin N) :
    ((outer f).symm x).val = f.e () ((inward x.2).val,x.1) := rfl

theorem side_agrees (w : ↥(U f ∩ V f)) :
    inner f (Pieces.v w) = ((outer f w).1,inward (outer f w).2) := by
  apply (inner f).symm.injective
  rw [Homeomorph.symm_apply_apply]
  apply Subtype.ext
  rw [inner_val,← outer_val (f := f) (x := outer f w),Homeomorph.symm_apply_apply]

theorem outer_near (w : ↥(U f ∩ V f)) (h : (outer f w).2.1.val < 2) :
    V f ∈ 𝓝 w.val := by
  let y := outer f w
  have he : w.val = f.e () ((inward y.2).val,y.1) :=
    (congrArg Subtype.val ((outer f).symm_apply_apply w)).symm.trans (outer_val f y)
  have hh : ‖(inward y.2).val‖ < 2 := (inward_norm _).trans_lt h
  rw [he]
  apply (f.chart ()).isOpenMap.image_mem_nhds
  exact mem_nhds_prod_iff.mpr ⟨closedBall 0 2,
    mem_interior_iff_mem_nhds.mp (ball_subset_interior_closedBall
      (mem_ball_zero_iff.mpr hh)),univ,univ_mem,Subset.rfl⟩

def cut (hs : SimplyConnectedSpace (Skin N)) : ProductTube (U f) (V f) := by
  have := width_contractible
  have := disk_contractible (E := N)
  exact {
    core := Skin E
    rim := Width × Skin N
    disk := Disk N
    outer := outer f
    inner := inner f
    simple_rim := trivial_product (Homeomorph.refl _) (contractible_pi Width) (simple_pi _)
    simple_disk := contractible_pi _
    preserves := fun z => congrArg Prod.fst (side_agrees f z) }

variable [ProperSpace E] [T2Space X]

theorem old_basis (hx : LocalBasis X) (he : LocalBasis (Skin E)) (hn : LocalBasis (Skin N)) :
    LocalBasis ↥(U f) :=
  f.local_outside (radii N) hx he ((width_basis.prod hn).homeo shell)

omit [ProperSpace E] [T2Space X] in
theorem overlap_basis (he : LocalBasis (Skin E)) (hn : LocalBasis (Skin N)) :
    LocalBasis ↥(U f ∩ V f) :=
  (he.prod (width_basis.prod hn)).homeo (outer f)

variable [ConnectedSpace X] [PathConnectedSpace (Skin E)] [PathConnectedSpace (Skin N)]

theorem old (hx : LocalBasis X) (he : LocalBasis (Skin E)) (hn : LocalBasis (Skin N)) :
    Pieces (U f) (V f) := by
  have := disk_contractible (E := N)
  have := width_contractible
  have hp := old_basis f hx he hn
  have hr : IsPathConnected (U f ∩ V f) := isPathConnected_iff_pathConnectedSpace.mpr
    ((outer f).symm.surjective.pathConnectedSpace (outer f).symm.continuous)
  have hu : IsPathConnected (U f) := by
    apply (f.pieces (radii N)).exterior_path (f.cover (radii N)) hp.charts
    rintro ⟨⟩
    rw [inter_comm]
    exact hr
  exact {
    left := f.closed_outside (radii N)
    right := f.closed_block (radii N).large ()
    cover := fun x => by
      rcases f.near_block (radii N) x with h | ⟨⟨⟩,h⟩
      · exact Or.inl h
      exact Or.inr h
    pathU := hu
    pathV := isPathConnected_iff_pathConnectedSpace.mpr
      ((inner f).symm.surjective.pathConnectedSpace (inner f).symm.continuous)
    pathW := hr
    chartU := hp.charts
    chartV := ((he.prod disk_basis).homeo (inner f)).charts
    chartW := (overlap_basis f he hn).charts
    chartX := hx.charts }

end Handle

end Parafree.Pro.Homology.Transport

end

