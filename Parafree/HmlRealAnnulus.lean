module

public import Parafree.HmlRealExterior
public import Parafree.HmlAnnulus

/-!
# The two boundary loops of a continuous annulus

There is no common basepoint. The path traced by the moving basepoint
identifies the lower central filtrations of the two fundamental groups.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval Path.Homotopic.Quotient

variable {X : Type} [TopologicalSpace X] {x y : X} {p : Path x x} {q : Path y y}

def Annulus (p : Path x x) (q : Path y y) : Prop :=
  ∃ F : ContinuousMap.Homotopy p.toContinuousMap q.toContinuousMap,
    ∀ s, F (s,0) = F (s,1)

theorem Annulus.square (h : Annulus p q) :
    ∃ v : Path x y, (p.trans v).Homotopic (v.trans q) := by
  obtain ⟨F,hF⟩ := h
  let v := (F.evalAt 0).cast p.source.symm q.source.symm
  have H := (Path.Homotopic.map_trans_evalAt F path01).pathCast p.source.symm q.target.symm
  refine ⟨v,?_⟩
  have he : (((path01.map p.continuous).trans (F.evalAt 1)).cast p.source.symm q.target.symm)
      = p.trans v := by
    apply Path.ext
    funext t
    simp only [Path.cast_coe,Path.trans_apply]
    split
    · rfl
    · exact (hF _).symm
  have he' : (((F.evalAt 0).trans (path01.map q.continuous)).cast p.source.symm q.target.symm)
      = v.trans q := by
    apply Path.ext
    funext t
    simp only [Path.cast_coe,Path.trans_apply]
    split <;> rfl
  rw [← he,← he']
  exact H

theorem Annulus.base_change (h : Annulus p q) :
    ∃ e : FundamentalGroup X x ≃* FundamentalGroup X y, e (cls p) = cls q := by
  obtain ⟨v,hv⟩ := h.square
  refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath v,?_⟩
  have he := Path.Homotopic.Quotient.eq.mpr hv
  rw [mk_trans,mk_trans] at he
  change (Path.Homotopic.Quotient.mk v).symm.trans
    ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk v)) =
      Path.Homotopic.Quotient.mk q
  rw [he,← trans_assoc,symm_trans,refl_trans]

theorem residual_equiv {G K : Type} [Group G] [Group K] (e : G ≃* K) (g : G) :
    g ∈ Revised.residual _ ↔ e g ∈ Revised.residual _ :=
  Orr.residual_iff_of_stages (j := e.toMonoidHom) (Revised.stages_of_epimorphism
    e.surjective (((MonoidHom.ker_eq_bot_iff _).mpr e.injective).le.trans bot_le)) g

theorem Annulus.residual (h : Annulus p q) :
    cls p ∈ Revised.residual _ ↔ cls q ∈ Revised.residual _ := by
  obtain ⟨e,he⟩ := h.base_change
  rw [residual_equiv e,he]

end Parafree.Pro.Homology.Transport

end

