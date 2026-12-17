module

public import Parafree.HmlStandardCircle

/-!
# A formulation in terms of local neighborhoods and product collars
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised CategoryTheory CategoryTheory.Limits

variable {X R : Type} [TopologicalSpace X] [TopologicalSpace R] {U V : Set X}

/-- A neighborhood basis of contractible subsets suffices, also at
points of the boundary. -/
def LocalBasis (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∀ O ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ O ∧ ContractibleSpace ↥W

def intoSet {x y : X} (p : Path x y) (h : ∀ t, p t ∈ U)
    (hx : x ∈ U) (hy : y ∈ U) : Path (⟨x,hx⟩ : U) ⟨y,hy⟩ where
  toFun t := ⟨p t,h t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

theorem LocalBasis.charts (h : LocalBasis X) : Charts X := by
  constructor
  · intro x O hO
    obtain ⟨W,hW,hs,hc⟩ := h x O hO
    exact ⟨W,hW,hs,isPathConnected_iff_pathConnectedSpace.mpr inferInstance⟩
  intro x
  obtain ⟨W,hW,_,hc⟩ := h x univ univ_mem
  refine ⟨W,hW,?_⟩
  intro a b p q hp hq
  have ha : a ∈ W := p.source ▸ hp 0
  have hb : b ∈ W := p.target ▸ hp 1
  exact (SimplyConnectedSpace.paths_homotopic (intoSet p hp ha hb)
    (intoSet q hq ha hb)).map (valMap W)

theorem path_circle : PathConnectedSpace MeridianCircle :=
  (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ))).pathConnectedSpace
    (AddCircle.continuous_mk' 1)

theorem path_rim [SimplyConnectedSpace R] (e : ↥U ≃ₜ MeridianCircle × R) : IsPathConnected U := by
  have := path_circle
  exact isPathConnected_iff_pathConnectedSpace.mpr
    (e.symm.surjective.pathConnectedSpace e.symm.continuous)

/-- The rim of each tube is a normal circle times a simply connected
factor R. All other data here concern sets, coordinates, or local topology. -/
structure Tubular (U V : Set X) (R : Type) [TopologicalSpace R] (m : ℕ) where
  caps : Caps X
  exterior : IsClosed U
  tubes : IsClosed V
  cover (x : X) : U ∈ 𝓝 x ∨ V ∈ 𝓝 x
  path : IsPathConnected U
  charts : LocalBasis ↥U
  parts : Parts V (Fin m)
  closed (i) : IsClosed (parts.part i)
  localTube (i) : LocalBasis ↥(parts.part i)
  simple (i) : SimplyConnectedSpace ↥(parts.part i)
  localRim (i) : LocalBasis ↥((parts.cut U).part i)
  coord (i) : ↥((parts.cut U).part i) ≃ₜ MeridianCircle × R

namespace Tubular

variable [SimplyConnectedSpace R] {m : ℕ} (T : Tubular U V R m) (o : U)

include T o in
def filling : Filled U V (Fin m) := by
  have path (i) := path_rim (T.coord i)
  choose x hx using fun i => (path i).nonempty
  let w (i) : ↥((T.parts.cut U).part i) := ⟨x i,hx i⟩
  have := isPathConnected_iff_pathConnectedSpace.mp T.path
  exact {
    caps := T.caps
    exterior := T.exterior
    tubes := T.tubes
    cover := T.cover
    path := T.path
    charts := T.charts.charts
    parts := T.parts
    closed := T.closed
    connected := fun i => by
      have := T.simple i
      exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    localTube := fun i => (T.localTube i).charts
    simple := fun i => by
      have := T.simple i
      exact simple_pi _
    pathRim := path
    localRim := fun i => (T.localRim i).charts
    point := w
    circle := fun i => rimGroup (T.coord i) (simple_pi R) (w i)
    o := o
    route := fun i => PathConnectedSpace.somePath _ o }

variable [CompactSpace X] [T2Space X]

/-- There are no hypotheses on the homology or fundamental group of
the exterior. The map over the initial bordism appears only in the
last, quantified, part of the conclusion. -/
theorem theoremF_ii_from_tubes :
    Group.FG (FundamentalGroup ↥U o) ∧
    Subgroup.normalClosure (range (T.filling o).meridian) = ⊤ ∧
    IsIso (Orr.inducedH (T.filling o).free 1) ∧
    IsZero (Surface.second ℤ (FundamentalGroup ↥U o)) ∧
    Orr.Stages (T.filling o).free ∧ SphereFilling.CochranData (T.filling o).meridian ∧
    ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [PathConnectedSpace Y]
      (y : Y) (_ : LocalBasis Y) (q : FundamentalGroup Y y →* red (FundamentalGroup ↥U o))
      (b : FundamentalGroup ↥U o →* FundamentalGroup Y y),
      q.comp b = reduceGroup _ → Controlled y q b := by
  obtain ⟨a,b,c,d,e,f,g⟩ := (T.filling o).theoremF_ii_topological
  exact ⟨a,b,c,d,e,f,fun y h => g y h.charts⟩

end Tubular

end Parafree.Pro.Homology.Transport

end

