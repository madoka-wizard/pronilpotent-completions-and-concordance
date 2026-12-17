module

public import Parafree.HmlSurgerySeries

/-!
# Theorem F(ii), finite loop representatives and the marked quotient
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised Kan Kan.Cells Kan.Edge

variable {G X Q : Type} [Group G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PathConnectedSpace X] [Group Q]

theorem finite_loop_kernel [Group.IsFinitelyPresented Q] (o : X) (l : Charts X)
    (q : FundamentalGroup X o →* Q) (hq : Function.Surjective q) :
    ∃ L : Set (Path o o), L.Finite ∧ Subgroup.normalClosure (cls '' L) = q.ker := by
  obtain ⟨s⟩ := l.short
  have := fg_pi s o
  obtain ⟨S,hS,he⟩ := finite_normal_kernel hq
  choose p hp using fun g : FundamentalGroup X o => cls_surj g
  refine ⟨p '' S,hS.image _,?_⟩
  rw [image_image,show (fun x => cls (p x)) = id from funext hp,image_id,he]

/-- In any realization of these surgery instructions, the actual
composite from the boundary is the specified quotient after identifying
the target. This statement does not postulate a smooth realization. -/
def Controlled (o : X) (q : FundamentalGroup X o →* red G)
    (b : G →* FundamentalGroup X o) : Prop :=
  ∃ L : Set (Path o o), L.Finite ∧ Subgroup.normalClosure (cls '' L) = q.ker ∧
    ∀ {B : Type} [Group B] (f : FundamentalGroup X o →* B), Series f (cls '' L) →
    (∃ e : B ≃* red G, e.toMonoidHom.comp f = q ∧
      e.toMonoidHom.comp (f.comp b) = reduceGroup G) ∧
    Function.Surjective (f.comp b) ∧ (f.comp b).ker = Revised.residual G ∧ Orr.Stages (f.comp b)

theorem marked_control [Group.IsFinitelyPresented (red G)] (o : X) (l : Charts X)
    (q : FundamentalGroup X o →* red G) (b : G →* FundamentalGroup X o)
    (hb : q.comp b = reduceGroup G) : Controlled o q b := by
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (Revised.residual G) x
    exact ⟨b a,DFunLike.congr_fun hb a⟩
  obtain ⟨L,hL,he⟩ := finite_loop_kernel o l q hq
  refine ⟨L,hL,he,?_⟩
  intro B _ f hf
  obtain ⟨e,hf'⟩ := hf.exact.identify hq he
  have hz : e.toMonoidHom.comp (f.comp b) = reduceGroup G := by
    rw [← MonoidHom.comp_assoc,hf',hb]
  obtain ⟨_,hs,hk,ht⟩ := SphereFilling.exterior_map (f.comp b) (f.comp b)
    e (MulEquiv.refl _) (MulEquiv.refl _) (DFunLike.congr_fun hz) (fun _ => rfl)
  exact ⟨⟨e,hf',hz⟩,hs,hk,ht⟩

/-- Combining the homology calculation after sphere filling with
the topological surgery calculation. The initial bordism map is
specified on the boundary only. -/
theorem theoremF_ii_marked {M S : Shape} {m : ℕ}
    (T : Attaching (Fin m) S M) (v : S.obj 0) [Subsingleton (S.obj 1)]
    (hx : Vogel.FiniteType M) (hπ : Connected T.space.Loops)
    (h₂ : Subsingleton (T.space.ReducedH 2)) (o : X) (l : Charts X)
    (q : FundamentalGroup X o →* red (Fundamental M))
    (b : Fundamental M →* FundamentalGroup X o) (hb : q.comp b = reduceGroup _) :
    SphereFilling.CochranData (SphereFilling.mer T v) ∧ Controlled o q b := by
  obtain ⟨_,_,_,_,hd⟩ := SphereFilling.theoremF_ii_algebra T v hx hπ h₂
  have := hd.2.2.1
  exact ⟨hd,marked_control o l q b hb⟩

end Parafree.Pro.Homology.Transport

end

