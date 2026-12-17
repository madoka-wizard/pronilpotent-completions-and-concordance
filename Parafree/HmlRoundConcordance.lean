module

public import Parafree.HmlTorusWindings

/-!
# Geometric concordances in the cylinder on the standard three-sphere
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

abbrev CircleLink (m : ℕ) := Framing (Fin m) MeridianCircle ℂ (Round 3)

namespace CircleLink

variable {m : ℕ} (L : CircleLink m)

theorem charts : LocalBasis ↥(L.outside planeRadii) :=
  L.local_outside planeRadii (round_basis 2) circle_basis annular_basis

theorem connected : IsPathConnected (L.outside planeRadii) := by
  have := round_path 2
  have := path_circle
  have := width_contractible
  have hb := radialCoords.symm.surjective.pathConnectedSpace radialCoords.symm.continuous
  apply (L.pieces planeRadii).exterior_path (L.cover planeRadii) (charts L).charts
  intro i
  let e := L.rimHomeo planeRadii i
  exact isPathConnected_iff_pathConnectedSpace.mpr
    (e.symm.surjective.pathConnectedSpace e.symm.continuous)

end CircleLink

/-- Open normal coordinates for the annuli. The height on the interior
of each annulus is unconstrained. -/
structure RoundConcordance (m : ℕ) where
  f : Framing (Fin m) (I × MeridianCircle) ℂ (I × Round 3)
  low : f.EndAt 0
  high : f.EndAt 1

namespace RoundConcordance

variable {m : ℕ} (C : RoundConcordance m)

abbrev U := C.f.outside planeRadii
abbrev V := C.f.total planeRadii
abbrev boundary (a : I) := face (Round 3) a ∩ C.U

def tube : Tube C.U C.V (TorusCollar m) :=
  C.f.annuli planeRadii (by
    intro i z t s a ha
    rcases ha with rfl | rfl
    · exact C.low i z t s
    exact C.high i z t s)

def core (i : Fin m) (x : I × MeridianCircle) := C.f.e i (0,x)

theorem embedded (i : Fin m) : IsEmbedding (C.core i) := by
  have h : Continuous (fun x : I × MeridianCircle => ((0:ℂ),x)) :=
    continuous_const.prodMk continuous_id
  exact (((C.f.chart i).continuous.comp h).isClosedEmbedding
    (fun _ _ he => congrArg Prod.snd ((C.f.chart i).injective he))).isEmbedding

theorem disjoint {i j : Fin m} (h : i ≠ j) :
    Disjoint (range (C.core i)) (range (C.core j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,rfl⟩ ⟨w,hw⟩
  exact h (C.f.separate hw.symm)

theorem proper (i : Fin m) (x : I × MeridianCircle) :
    ((C.core i x).1 = 0 ↔ x.1 = 0) ∧ ((C.core i x).1 = 1 ↔ x.1 = 1) :=
  ⟨C.low i 0 x.1 x.2,C.high i 0 x.1 x.2⟩

theorem end_topology {a : I} (h : C.f.EndAt a) :
    IsPathConnected (C.boundary a) ∧ LocalBasis ↥(C.boundary a) := by
  have := isPathConnected_iff_pathConnectedSpace.mp (CircleLink.connected h.frame)
  let e := h.homeo planeRadii
  exact ⟨isPathConnected_iff_pathConnectedSpace.mpr
    (e.symm.surjective.pathConnectedSpace e.symm.continuous),
    (CircleLink.charts h.frame).homeo e⟩

theorem detects {a : I} (h : C.f.EndAt a) (t : Cylinder C.U C.V (face (Round 3) a))
    (x : C.boundary a) (g : FundamentalGroup ↥(C.boundary a) x) :
    g ∈ Revised.residual _ ↔
    FundamentalGroup.map (endMap (face (Round 3) a) C.U) x g ∈ Revised.residual _ := by
  have hd := C.end_topology h
  have : CompactSpace ↥(C.boundary a) :=
    isCompact_iff_compactSpace.mp ((face_closed a).inter C.tube.exterior).isCompact
  have := isPathConnected_iff_pathConnectedSpace.mp hd.1
  obtain ⟨s⟩ := hd.2.charts.short
  exact t.residual_pi x s g

end RoundConcordance

end Parafree.Pro.Homology.Transport

end

