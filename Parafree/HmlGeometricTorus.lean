module

public import Parafree.HmlGeometricSublink

/-!
# The thin boundary torus and arbitrary points of the thickened collar
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised Orr

namespace CircleLink

open Handle Slicing Multiplicative

variable {m : ℕ}

def band (z : LoopSphere) : RingBand :=
  ⟨z.val,(band_iff z.val).mpr (by rw [skin_norm]; exact ⟨le_rfl,by norm_num⟩)⟩

def tag (i : Fin m) : C(Torus,TorusCollar m) :=
  ⟨fun y => (i,band y.2,y.1),continuous_const.prodMk
    (((continuous_subtype_val.comp continuous_snd).subtype_mk _).prodMk continuous_fst)⟩

def parameter (m : ℕ) : C(TorusCollar m,MeridianCircle) :=
  ⟨fun x => x.2.2,continuous_snd.snd⟩

theorem degree (x : TorusCollar m) (g : FundamentalGroup (TorusCollar m) x) :
    (TorusCollar.degrees x g).2 =
      windingNumber x.2.2 (FundamentalGroup.map (parameter m) x g) := by
  obtain ⟨p,rfl⟩ := cls_surj g
  rfl

theorem tagged_degree (i : Fin m) (x : Torus) (g : FundamentalGroup Torus x)
    (h : FundamentalGroup.map (fstMap MeridianCircle LoopSphere) x g =
      generator (windingNumber x.1)) :
    (TorusCollar.degrees (tag i x) (FundamentalGroup.map (tag i) x g)).2 = ofAdd 1 := by
  rw [degree,← MonoidHom.comp_apply,← pi_comp]
  change windingNumber x.1 (FundamentalGroup.map (fstMap MeridianCircle LoopSphere) x g) = _
  rw [h,generator,MulEquiv.apply_symm_apply]

theorem relocate (i : Fin m) (z : LoopSphere) (w : RingBand) (t : MeridianCircle) :
    Nonempty (Path (tag i (t,z)) (i,w,t)) := by
  have := path_circle
  have := width_contractible
  have hb := radialCoords.symm.surjective.pathConnectedSpace radialCoords.symm.continuous
  let r := PathConnectedSpace.somePath (band z) w
  exact ⟨r.map (show Continuous (fun a : RingBand => (i,a,t)) from
    continuous_const.prodMk (continuous_id.prodMk continuous_const))⟩

theorem move_degree (i : Fin m) (z : LoopSphere) (w : RingBand) (t : MeridianCircle)
    (p : Path (tag i (t,z)) (i,w,t)) (g : FundamentalGroup (TorusCollar m) (tag i (t,z))) :
    (TorusCollar.degrees (i,w,t) (shift p g)).2 =
      (TorusCollar.degrees (tag i (t,z)) g).2 := by
  rw [degree,degree,← natural]
  let a : Path t t := p.map (parameter m).continuous
  let b : FundamentalGroup MeridianCircle t := FundamentalGroup.map (parameter m) _ g
  change windingNumber t (shift a b) = windingNumber t b
  rw [shift_conjugate,map_mul,map_mul,map_inv,mul_comm (windingNumber t (cls a)),
    mul_inv_cancel_right]

end CircleLink

end Parafree.Pro.Homology.Transport

end

