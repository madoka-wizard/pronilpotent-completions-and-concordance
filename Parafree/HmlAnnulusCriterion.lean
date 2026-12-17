module

public import Parafree.HmlGeometricTorus

/-!
# Concordance invariance in geometric exteriors with no presentation on either end
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised Orr

namespace CircleLink

open Handle

variable {m : ℕ} (C : RoundConcordance m)

theorem via_equiv {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(X,Z)) (e : Y ≃ₜ Z) (h : (cmap e).comp f = g)
    (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.map f x a ∈ Revised.residual _ ↔
    FundamentalGroup.map g x a ∈ Revised.residual _ := by
  subst g
  rw [pi_comp,MonoidHom.comp_apply]
  exact residual_equiv (MulEquiv.ofBijective _ (homeo_pi e (f x))) _

theorem low_wall (i : Fin m) (x : Torus) (a : FundamentalGroup Torus x) :
    FundamentalGroup.map C.tube.low _ (FundamentalGroup.map (tag i) x a) ∈ Revised.residual _ ↔
    FundamentalGroup.map ((disks C.low.frame).wall i) x a ∈ Revised.residual _ := by
  rw [← MonoidHom.comp_apply,← pi_comp]
  exact via_equiv (C.tube.low.comp (tag i)) ((disks C.low.frame).wall i)
    (C.low.homeo planeRadii) (ContinuousMap.ext fun _ => Subtype.ext rfl) x a

theorem high_wall (i : Fin m) (x : Torus) (a : FundamentalGroup Torus x) :
    FundamentalGroup.map C.tube.high _ (FundamentalGroup.map (tag i) x a) ∈ Revised.residual _ ↔
    FundamentalGroup.map ((disks C.high.frame).wall i) x a ∈ Revised.residual _ := by
  rw [← MonoidHom.comp_apply,← pi_comp]
  exact via_equiv (C.tube.high.comp (tag i)) ((disks C.high.frame).wall i)
    (C.high.homeo planeRadii) (ContinuousMap.ext fun _ => Subtype.ext rfl) x a

theorem collar_iff (x : TorusCollar m) (g : FundamentalGroup (TorusCollar m) x) :
    FundamentalGroup.map C.tube.low x g ∈ Revised.residual _ ↔
    FundamentalGroup.map C.tube.high x g ∈ Revised.residual _ := by
  rw [C.detects C.low C.tube.lower,C.detects C.high C.tube.upper]
  obtain ⟨p,rfl⟩ := cls_surj g
  exact (C.tube.annulus p).residual

theorem wall_iff (i : Fin m) (x : Torus) (a : FundamentalGroup Torus x) :
    FundamentalGroup.map ((disks C.low.frame).wall i) x a ∈ Revised.residual _ ↔
    FundamentalGroup.map ((disks C.high.frame).wall i) x a ∈ Revised.residual _ := by
  rw [← low_wall,← high_wall]
  exact collar_iff C _ _

theorem invariant : Deep C.low.frame ↔ Deep C.high.frame := by
  unfold Deep
  simp only [wall_iff C]

end CircleLink

end Parafree.Pro.Homology.Transport

end

