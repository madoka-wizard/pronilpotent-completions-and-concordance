module

public import Parafree.HmlTubeComponents

/-!
# Transport on one meridional circle and its basing path
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X G Q : Type} [TopologicalSpace X] [Group G] [Group Q] {S U : Set X}
    {f g u : X → X → G} {o : S} {z : U} {φ : FundamentalGroup ↥S o →* G}

omit [Group G] in
theorem Agree.reverse (h : Agree S f g) : Agree S g f := by
  intro x hx
  obtain ⟨O,hO,ho⟩ := h x hx
  exact ⟨O,hO,fun _ hy _ hz => (ho _ hy _ hz).symm⟩

omit [Group G] in
theorem Agree.trans (h : Agree S f g) (k : Agree S g u) : Agree S f u := by
  intro x hx
  obtain ⟨O,hO,ho⟩ := h x hx
  obtain ⟨W,hW,hw⟩ := k x hx
  exact ⟨O ∩ W,inter_mem hO hW,fun _ hy _ hz =>
    (ho _ hy.1 _ hz.1).trans (hw _ hy.2 _ hz.2)⟩

theorem Agree.map (h : Agree S f g) (q : G →* Q) :
    Agree S (fun x y => q (f x y)) (fun x y => q (g x y)) := by
  intro x hx
  obtain ⟨O,hO,ho⟩ := h x hx
  exact ⟨O,hO,fun _ hy _ hz => congrArg q (ho _ hy _ hz)⟩

theorem Represents.congr (h : Represents S o φ f) (hg : Flat S g) (he : Agree S g f) :
    Represents S o φ g :=
  ⟨hg,fun p => (h.value p).congr (continuous_subtype_val.comp p.continuous)
    (fun t => (p t).property) he⟩

theorem Represents.map (h : Represents S o φ f) (q : G →* Q) :
    Represents S o (q.comp φ) (fun x y => q (f x y)) := by
  refine ⟨h.flat.map q,fun p => ?_⟩
  have hv := (h.value p).map q
  rw [map_inv] at hv
  exact hv

theorem Flat.represents (h : Flat S f) (o : S) : ∃ φ, Represents S o φ f := by
  obtain ⟨φ,hφ⟩ := h.restrict.holonomy o
  exact ⟨φ,h,hφ⟩

def based (i : S ⊆ U) (o : S) (r : Path (incl i o) z) :
    FundamentalGroup ↥S o →* FundamentalGroup ↥U z :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath r).toMonoidHom.comp
    (FundamentalGroup.map (incl i) o)

theorem Represents.on_based {ψ : FundamentalGroup ↥U z →* G}
    (h : Represents U z ψ f) (k : Represents S o φ f)
    {i : S ⊆ U} (r : Path (incl i o) z) (b : FundamentalGroup ↥S o) :
    (ψ (based i o r b))⁻¹ =
      (h.flat.restrict.weight r)⁻¹ * ((φ b)⁻¹ * h.flat.restrict.weight r) := by
  obtain ⟨p,rfl⟩ := cls_surj b
  let m := p.map (incl i).continuous
  let l := r.symm.trans (m.trans r)
  have he : based i o r (cls p) = cls l := by
    unfold cls l
    rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_trans]
    rfl
  have hm : h.flat.restrict.weight m = (φ (cls p))⁻¹ :=
    (h.flat.restrict.follows m).unique (k.value p)
  have hl : (ψ (cls l))⁻¹ = h.flat.restrict.weight l :=
    (h.value l).unique (h.flat.restrict.follows l)
  rw [he,hl]
  unfold l
  rw [Flat.join,Flat.join,Flat.back,hm]

theorem Represents.abelian {A : Type} [CommGroup A] {w : X → X → A}
    {ψ : FundamentalGroup ↥U z →* A} {θ : FundamentalGroup ↥S o →* A}
    (h : Represents U z ψ w) (k : Represents S o θ w) {i : S ⊆ U}
    (r : Path (incl i o) z) (b : FundamentalGroup ↥S o) : ψ (based i o r b) = θ b := by
  apply inv_injective
  rw [h.on_based k r,mul_comm (θ b)⁻¹,inv_mul_cancel_left]

def generator {B : Type} [Group B] (e : B ≃* Multiplicative ℤ) :=
  e.symm (Multiplicative.ofAdd 1)

def assign {B : Type} [Group B] (e : B ≃* Multiplicative ℤ) (y : G) : B →* G :=
  ((zpowersHom G) y).comp e.toMonoidHom

theorem assign_generator {B : Type} [Group B] (e : B ≃* Multiplicative ℤ) (y : G) :
    assign e y (generator e) = y := by
  change (zpowersHom G) y (e (e.symm _)) = y
  rw [MulEquiv.apply_symm_apply,zpowersHom_apply]
  exact zpow_one _

theorem generator_ext {B : Type} [Group B] (e : B ≃* Multiplicative ℤ) {a b : B →* G}
    (h : a (generator e) = b (generator e)) : a = b := by
  have he : a.comp e.symm.toMonoidHom = b.comp e.symm.toMonoidHom := MonoidHom.ext_mint h
  refine MonoidHom.ext fun x => ?_
  obtain ⟨z,rfl⟩ := e.symm.surjective x
  exact DFunLike.congr_fun he z

theorem Flat.cyclic_lift (h : Flat S f) (o : S) (hc : IsPathConnected S)
    (l : Charts ↥S) (s : Short ↥S) (e : FundamentalGroup ↥S o ≃* Multiplicative ℤ)
    (q : Q →* G) (hq : Function.Surjective q) :
    ∃ w : X → X → Q, Flat S w ∧ Agree S f (fun x y => q (w x y)) := by
  obtain ⟨θ,hθ⟩ := h.represents o
  obtain ⟨b,hb⟩ := hq (θ (generator e))
  obtain ⟨v,hv⟩ := s.rep o (assign e b)
  have he : q.comp (assign e b) = θ := generator_ext e (by
    rw [MonoidHom.comp_apply,assign_generator,hb])
  obtain ⟨a,_,ha⟩ := (hv.map q).matching hθ he hc l
  choose d hd using fun x => hq (a x)
  let w (x y) := d x * v x y * (d y)⁻¹
  have hg : Gauge S v w d := by
    intro _ _
    exact ⟨univ,univ_mem,fun x _ y _ => by unfold w; rw [inv_mul_cancel_right]⟩
  refine ⟨w,hg.flat hv.flat (by intro x; simp [w,hv.flat.diag]),?_⟩
  intro x hx
  obtain ⟨O,hO,ho⟩ := ha x hx
  refine ⟨O,hO,?_⟩
  intro y hy z hz
  simp only [w,map_mul,map_inv,hd,ho _ hy _ hz,mul_inv_cancel_right]

end Parafree.Pro.Homology.Transport

end

