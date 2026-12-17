module

public import Parafree.HmlAttachKernel
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Fundamental groups of product neighborhoods and two contractible caps
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X Y Z T R : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace T] [TopologicalSpace R]

def TrivialPi (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, Subsingleton (FundamentalGroup X x)

theorem contractible_pi (X : Type) [TopologicalSpace X] [ContractibleSpace X] : TrivialPi X := by
  obtain ⟨y,⟨H⟩⟩ := id_nullhomotopic X
  intro x
  have hw (g : FundamentalGroup X x) : g = 1 := by
    obtain ⟨p,rfl⟩ := cls_surj g
    have ha : Annulus p (Path.refl y) := by
      let F : C(I × I,X) := ⟨fun z => H (z.1,p z.2),
        H.continuous.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))⟩
      refine ⟨⟨F,fun t => H.apply_zero _,fun t => H.apply_one _⟩,fun t => ?_⟩
      change H (t,p 0) = H (t,p 1)
      rw [p.source,p.target]
    obtain ⟨e,he⟩ := ha.base_change
    exact e.injective (he.trans (map_one e).symm)
  exact ⟨fun u v => (hw u).trans (hw v).symm⟩

theorem pi_comp (f : C(X,Y)) (g : C(Y,Z)) (x : X) :
    FundamentalGroup.map (g.comp f) x =
      (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) := by
  refine MonoidHom.ext fun a => ?_
  obtain ⟨p,rfl⟩ := cls_surj a
  rfl

theorem pi_comp_bij (f : C(X,Y)) (g : C(Y,Z)) (x : X) :
    Function.Bijective (FundamentalGroup.map (g.comp f) x) ↔
    Function.Bijective (FundamentalGroup.map g (f x) ∘ FundamentalGroup.map f x) := by
  rw [pi_comp]
  rfl

theorem pi_left (f : C(X,Y)) (g : C(Y,X)) (h : ∀ x, g (f x) = x) (x : X) :
    Function.Bijective (FundamentalGroup.map g (f x) ∘ FundamentalGroup.map f x) := by
  rw [← pi_comp_bij,show g.comp f = ContinuousMap.id X from ContinuousMap.ext h]
  have he : FundamentalGroup.map (ContinuousMap.id X) x = MonoidHom.id _ := by
    refine MonoidHom.ext fun a => ?_
    obtain ⟨p,rfl⟩ := cls_surj a
    rfl
  rw [he]
  exact Function.bijective_id

def cmap (e : X ≃ₜ Y) : C(X,Y) := ⟨e,e.continuous⟩

theorem homeo_pi (e : X ≃ₜ Y) (x : X) : Function.Bijective (FundamentalGroup.map (cmap e) x) :=
  (pi_left (cmap e) (cmap e.symm) e.symm_apply_apply x).of_comp_left
    (Function.Injective.of_comp (pi_left (cmap e.symm) (cmap e) e.apply_symm_apply (e x)).1)

def fstMap (Y Z : Type) [TopologicalSpace Y] [TopologicalSpace Z] : C(Y × Z,Y) :=
  ⟨Prod.fst,continuous_fst⟩

theorem pi_fst (h : TrivialPi Z) (x : Y × Z) :
    Function.Bijective (FundamentalGroup.map (fstMap Y Z) x) := by
  open Path.Homotopic in
    constructor
    · intro a b he
      have hl : projLeft (FundamentalGroup.toPath a) = projLeft (FundamentalGroup.toPath b) := he
      have hr : projRight (FundamentalGroup.toPath a) = projRight (FundamentalGroup.toPath b) :=
        (h x.2).elim _ _
      change FundamentalGroup.toPath a = FundamentalGroup.toPath b
      rw [← prod_projLeft_projRight (FundamentalGroup.toPath a),
        ← prod_projLeft_projRight (FundamentalGroup.toPath b),hl,hr]
    intro a
    refine ⟨FundamentalGroup.fromPath
      (prod (FundamentalGroup.toPath a) (Path.Homotopic.Quotient.refl x.2)),?_⟩
    exact projLeft_prod _ _

def firstCoord (e : X ≃ₜ Y × Z) := (fstMap Y Z).comp (cmap e)

theorem first_bij (e : X ≃ₜ Y × Z) (h : TrivialPi Z) (x : X) :
    Function.Bijective (FundamentalGroup.map (firstCoord e) x) :=
  (pi_comp_bij _ _ _).mpr ((pi_fst h _).comp (homeo_pi e x))

theorem same_coordinate (e : X ≃ₜ Y × Z) (d : T ≃ₜ Y × R) (f : C(X,T))
    (he : TrivialPi Z) (hd : TrivialPi R) (hf : ∀ x, (d (f x)).1 = (e x).1) (x : X) :
    Function.Bijective (FundamentalGroup.map f x) := by
  apply Function.Bijective.of_comp_left _ (first_bij d hd (f x)).1
  rw [← pi_comp_bij,show (firstCoord d).comp f = firstCoord e from ContinuousMap.ext hf]
  exact first_bij e he x

theorem trivial_product (e : X ≃ₜ Y × Z) (hy : TrivialPi Y) (hz : TrivialPi Z) :
    TrivialPi X := fun x => ⟨fun _ _ => (first_bij e hz x).1 ((hy _).elim _ _)⟩

theorem trivial_of_caps [CompactSpace X] [T2Space X] {U V : Set X} (h : Pieces U V)
    [ContractibleSpace ↥U] [ContractibleSpace ↥V] : TrivialPi X := by
  obtain ⟨x,hx⟩ := h.pathW.nonempty
  let o : ↥(U ∩ V) := ⟨x,hx⟩
  have hk : Function.Surjective (Pieces.k o) :=
    fun _ => ⟨1,(contractible_pi ↥V (Pieces.v o)).elim _ _⟩
  have hj := (h.vanKampen o).surj hk
  have hs : Subsingleton (FundamentalGroup X x) := by
    constructor
    intro a b
    obtain ⟨u,rfl⟩ := hj a
    obtain ⟨v,rfl⟩ := hj b
    rw [(contractible_pi ↥U (Pieces.u o)).elim u v]
  have ha : U ∪ V = univ := eq_univ_of_forall fun y =>
    (h.cover y).imp mem_of_mem_nhds mem_of_mem_nhds
  have : PathConnectedSpace X := pathConnectedSpace_iff_univ.mpr
    (ha ▸ h.pathU.union h.pathV ⟨x,hx⟩)
  intro y
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x
  exact ⟨fun a b => e.injective (hs.elim _ _)⟩

end Parafree.Pro.Homology.Transport

end

