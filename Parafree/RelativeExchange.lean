module

public import Parafree.RelativeBasis
public import Parafree.AffineStep
import Lean.Elab.Tactic.Omega

/-!
# Exchange of equal-size generating sets in a residually finite group
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

theorem hopf [Group.FG G] (hr : ResiduallyP G 2) (f : G →* G)
    (hs : Function.Surjective f) : Function.Injective f := by
  intro x y he
  by_contra hn
  obtain ⟨Q,hQ,hF,_,π,hπ⟩ := hr _ (mt mul_inv_eq_one.mp hn)
  have := finite_hom_of_fg (G := G) (Q := Q)
  let c (a : G →* Q) := a.comp f
  have hc : Function.Injective c := by
    intro a b hab
    ext z
    obtain ⟨t,rfl⟩ := hs z
    exact DFunLike.congr_fun hab t
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hc π
  rw [← ha,map_mul,map_inv,ne_eq,mul_inv_eq_one] at hπ
  exact hπ (congrArg a he)

theorem exchange [Group.FG V] (hr : ResiduallyP G 2)
    {Y Z : Finset G} (hy : Generates U V Y) (hz : Generates U V Z)
    (hc : Y.card = Z.card) (h : Extends U V Y) : Extends U V Z := by
  classical
  let e : ↥Y ≃ ↥Z := Fintype.equivOfCardEq (by simpa using hc)
  let ρ (g : G) : V := if hv : g ∈ V then ⟨g,hv⟩ else 1
  have hρ (g : G) (hg : g ∈ V) : (ρ g).val = g := by simp [ρ,hg]
  have hρ' : Law U ρ := by
    intro a ha b hb
    apply Subtype.ext
    rw [Subgroup.coe_mul,hρ _ (hy.le (U.mul_mem ha hb)),hρ _ (hy.le ha),hρ _ (hy.le hb)]
  let v (g : G) : V := if hg : g ∈ Y then
    ⟨(e ⟨g,hg⟩).val,hz.mem (e ⟨g,hg⟩).property⟩ else 1
  obtain ⟨a,ha,hu,hv⟩ := h V ρ v hρ'
  let f := ha.hom
  have hf (t : Y) : (f ⟨t.val,hy.mem t.property⟩).val = (e t).val := by
    change (a t.val).val = _
    rw [hv _ t.property]
    simp [v,t.property]
  have hu' (t : U) : (f ⟨t.val,hy.le t.property⟩).val = t.val := by
    change (a t.val).val = _
    rw [hu _ t.property,hρ _ (hy.le t.property)]
  have hs : Function.Surjective f := by
    have hm : V ≤ (V.subtype.comp f).range := by
      apply hz.least
      · intro g hg
        exact ⟨_,hu' ⟨g,hg⟩⟩
      intro g hg
      let t := e.symm ⟨g,hg⟩
      exact ⟨_,(hf t).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
    intro g
    obtain ⟨t,ht⟩ := hm g.property
    exact ⟨t,Subtype.ext ht⟩
  let φ := MulEquiv.ofBijective f ⟨hopf (Almost.on_subgroup hr V.subtype_injective) f hs,hs⟩
  intro D _ b z hb
  let z' (g : G) : D := if h : g ∈ Y then z (e ⟨g,h⟩).val else 1
  obtain ⟨c,hc,h₁,h₂⟩ := h D b z' hb
  obtain ⟨k,hk,h₃⟩ := Law.extend (hc.hom.comp φ.symm.toMonoidHom)
  have he (t : V) : k (f t).val = c t.val := by
    rw [h₃]
    change c (φ.symm (φ t)).val = _
    rw [φ.symm_apply_apply]
  refine ⟨k,hk,?_,?_⟩
  · intro g hg
    exact (congrArg k (hu' ⟨g,hg⟩)).symm.trans ((he _).trans (h₁ g hg))
  intro g hg
  let t := e.symm ⟨g,hg⟩
  have ht : (e t).val = g := congrArg Subtype.val (e.apply_symm_apply _)
  rw [← ht,← hf,he,h₂ _ t.property]
  simp [z',t.property,hf t]

end Parafree.Coherence
