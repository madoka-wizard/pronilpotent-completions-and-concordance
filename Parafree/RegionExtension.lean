module

public import Parafree.RegionLabels
import Lean.Elab.Tactic.Omega

/-!
# Extension of a prescribed solution in the block case
-/

@[expose] public section

namespace Parafree.Almost

universe u v w z b
open MulAction

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {F : Type b} [Group F] {π : F →* G} {K : Type u} [Group K] {q : K →* G}

variable {I : Type w} [MulAction G I] {Z : Type z} {W : World G V I Z}
  {H : Subgroup G} {C : ActionLift π V}


/-- The extension is required to agree exactly, even when the witnessing
gauge functions are replaced. -/
def Extends (C : ActionLift π V) (q : K →* G) (ρ : H →* F) : Prop :=
  ∃ σ : K →* F, C.Solves q σ ∧ ∀ k (hk : q k ∈ H), σ k = ρ ⟨_,hk⟩

namespace Gauge

variable {ρ : H →* F} (P : Gauge C H.subtype ρ) (W : World G V I Z) (q : K →* G)

noncomputable def along (v : V) := P.val W.base * (P.labels W q).potential v

theorem along_base (R : W.Arranged q H) : P.along W q W.base = P.val W.base := by
  rw [along,(P.labels W q).potential_base R,mul_one]

theorem along_proj (R : W.Arranged q H) (v : V) (hv : v ∈ W.core q.range) :
    π (P.along W q v) = 1 := by
  obtain ⟨n,h⟩ := (P.labels W q).potential_route R (R.fits _ hv)
  rw [along,map_mul,P.proj,P.route_proj h,one_mul]

noncomputable def sectionVal (k : K) :=
  P.along W q (q k • W.base) * C.val (q k) W.base * (P.val W.base)⁻¹

theorem along_change (R : W.Arranged q H) (k : K) (v : V) (hv : v ∈ W.core q.range) :
    P.along W q (q k • v) * C.val (q k) v = P.sectionVal W q k * P.along W q v := by
  obtain ⟨n,h⟩ := (P.labels W q).potential_route R (R.fits _ hv)
  have he := (P.labels W q).potential_trans R (R.anchor k) (P.route_move h k)
  simp only [sectionVal,along,he,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]

theorem section_mul (R : W.Arranged q H) (k l : K) :
    P.sectionVal W q (k*l) = P.sectionVal W q k * P.sectionVal W q l := by
  have he := P.along_change W q R k (q l • W.base) (W.smul_base_core (q.rangeRestrict l).property)
  rw [sectionVal,map_mul,mul_smul,C.mul,← mul_assoc,he]
  simp only [sectionVal,mul_assoc]

theorem section_spec (R : W.Arranged q H) (k : K) (hk : q k ∈ H) :
    P.sectionVal W q k = ρ ⟨_,hk⟩ := by
  have he : (q 1)⁻¹ * q k ∈ H := by simpa using hk
  have hm : q k • W.base ∈ W.region q H 1 := by
    rw [W.region_same q he]; exact W.anchor_mem q _ _
  have hx := (P.labels W q).potential_eq R
    (World.Labels.Route.one _ 1 (W.base_mem q H) hm)
  rw [sectionVal,along,hx,P.labels_one,mul_inv_cancel_left]
  exact mul_inv_eq_of_eq_mul (P.change (⟨_,hk⟩ : H) W.base)

include P in
theorem extends_arranged (R : W.Arranged q H) (hf : NoFiniteSubgroups G)
    (hi : Function.Injective q) : Extends C q ρ := by
  let σ := MonoidHom.mk' (P.sectionVal W q) (P.section_mul W q R)
  refine ⟨σ,C.solves_on_core W hf hi σ ?_ ?_,P.section_spec W q R⟩
  · intro k
    change π (P.sectionVal W q k) = q k
    rw [sectionVal,map_mul,map_mul,map_inv,P.along_proj W q R (q k • W.base)
      (W.smul_base_core (q.rangeRestrict k).property),C.proj,P.proj]
    simp
  intro v hv
  refine ⟨_,P.along_proj W q R v hv,fun k hk => ?_⟩
  have he := P.along_change W q R k v hv
  rw [hk] at he
  exact he

end Gauge

end Parafree.Almost
