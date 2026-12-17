module

public import Parafree.HmlStallingsCochran
public import Parafree.HmlFibreMagnus
public import Parafree.MagnusCentralizer
public import Mathlib.RingTheory.Noetherian.Orzech

/-!
# Homology boundary links and preferred longitudes

No meridian marking of the free quotient is assumed.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Orr.Diagram

open Revised Multiplicative

variable {α : Type} [DecidableEq α] (D : Diagram α)

def weight (i : α) : FreeGroup (Arc D.count) →* Multiplicative ℤ :=
  FreeGroup.lift fun a => ofAdd (if a.1 = i then 1 else 0)

theorem weight_of (i : α) (a : Arc D.count) :
    D.weight i (FreeGroup.of a) = ofAdd (if a.1 = i then 1 else 0) :=
  FreeGroup.lift_apply_of

theorem weight_rel (i : α) : D.Relations (D.weight i) := by
  constructor
  · intro k j
    rw [weight_of,weight_of,mul_comm _ (ofAdd _),mul_assoc,inv_mul_cancel,mul_one]
  · intro k
    rw [weight_of,weight_of]
    rfl

/-- The exponent sum in component i of the last partial longitude. -/
theorem weight_last (i : α) :
    (D.weight i (D.successive i (D.count i))).toAdd = D.self i := by
  let v (n : ℕ) : ℤ := if h : n < D.count i then
      if (D.over i ⟨n,h⟩).1 = i then D.sign i ⟨n,h⟩ else 0
    else 0
  have he (n : ℕ) : (D.weight i (D.successive i n)).toAdd =
      ∑ j ∈ Finset.range n, v j := by
    induction n with
    | zero => simp [successive]
    | succ n ih =>
      rw [successive,map_mul,toAdd_mul,ih,Finset.sum_range_succ]
      congr 1
      by_cases h : n < D.count i
      · rw [dif_pos h,factor,map_zpow,weight_of,toAdd_zpow,toAdd_ofAdd,zsmul_eq_mul,
          Int.cast_id,show v n = _ from dif_pos h]
        split <;> simp only [mul_one,mul_zero]
      · simp [v,h]
  rw [he,Finset.sum_range]
  exact Finset.sum_congr rfl fun j _ => dif_pos j.isLt

theorem preferred_character (i : α) :
    ∃ χ : D.presentation.GroupOf →* Multiplicative ℤ,
      χ (D.presentation.m (FreeGroup.of i)) ≠ 1 ∧ χ (D.presentation.longitude i) = 1 := by
  obtain ⟨χ,hχ,_⟩ := D.universal _ (D.weight_rel i)
  have ha (w) : χ (D.presentation.arc w) = D.weight i w := DFunLike.congr_fun hχ w
  have hm : χ (D.presentation.m (FreeGroup.of i)) = ofAdd 1 := by
    rw [D.presentation.m_of,ha,weight_of]
    exact congrArg ofAdd (if_pos rfl)
  refine ⟨χ,?_,?_⟩
  · rw [hm]
    exact fun h => one_ne_zero (congrArg toAdd h : (1 : ℤ) = 0)
  rw [Wirtinger.longitude,Wirtinger.longitudeWord,map_mul,map_zpow,← D.presentation.m_of,
    map_mul,map_zpow,hm,ha]
  apply toAdd.injective
  change ((ofAdd (1 : ℤ)) ^ (-D.self i) * D.weight i (D.successive i (D.count i))).toAdd = _
  rw [toAdd_mul,toAdd_zpow,toAdd_ofAdd,zsmul_eq_mul,Int.cast_id,mul_one,weight_last,
    neg_add_cancel,toAdd_one]

theorem cyclic_detection {B : Type} [Group B] {x y : B}
    (hc : IsCyclic (Subgroup.centralizer ({x} : Set B))) (h : Commute x y)
    (χ : B →* Multiplicative ℤ) (hx : χ x ≠ 1) (hy : χ y = 1) : y = 1 := by
  let C := Subgroup.centralizer ({x} : Set B)
  let a : C := ⟨x,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  let b : C := ⟨y,Subgroup.mem_centralizer_singleton_iff.mpr h.symm.eq⟩
  obtain ⟨g,hg⟩ : ∃ g : C, ∀ z : C, z ∈ Subgroup.zpowers g := IsCyclic.exists_generator
  let t := χ.comp C.subtype
  have hn : t g ≠ 1 := by
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
    have ht : t a ≠ 1 := hx
    exact fun e => ht (by rw [← hk,map_zpow,e,one_zpow])
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
  have he : t b = 1 := hy
  rw [← hk,map_zpow,IsMulTorsionFree.zpow_eq_one_iff_right hn] at he
  rw [he,zpow_zero] at hk
  exact congrArg Subtype.val hk.symm

omit [DecidableEq α] in
theorem ab_hopfian [Finite α] (v : FreeGroup α →* FreeGroup α)
    (hs : Function.Surjective (Abelianization.map v)) :
    Function.Bijective (Abelianization.map v) := by
  let e : Ab (FreeGroup α) ≃+ (α →₀ ℤ) := FreeAbelianGroup.equivFinsupp α
  let _ := Fintype.ofFinite α
  let _ := Module.Finite.of_surjective e.symm.toIntLinearEquiv.toLinearMap e.symm.surjective
  let f := (MonoidHom.toAdditive (Abelianization.map v)).toIntLinearMap
  have hf : Function.Surjective f := fun x => by
    obtain ⟨y,hy⟩ := hs x.toMul
    exact ⟨Additive.ofMul y,congrArg Additive.ofMul hy⟩
  have hi := IsNoetherian.injective_of_surjective_endomorphism f hf
  exact ⟨fun x y h => congrArg Additive.toMul
    (hi (a₁ := Additive.ofMul x) (a₂ := Additive.ofMul y) (congrArg Additive.ofMul h)),hs⟩

end Parafree.Pro.Homology.Orr.Diagram

end

noncomputable section

namespace Parafree.Pro.Homology.Orr.Diagram

open Revised

variable {m : ℕ} (D : Diagram (Fin m))

/-- The free quotient may send the meridians to any normally generating tuple. -/
def HomologyBoundary : Prop :=
  ∃ u : D.presentation.GroupOf →* FreeGroup (Fin m), Function.Surjective u

theorem epi_ab {u : D.presentation.GroupOf →* FreeGroup (Fin m)}
    (hu : Function.Surjective u) : Function.Bijective (Abelianization.map u) ∧
    Function.Bijective (Abelianization.map (u.comp D.presentation.m)) := by
  have hs : Function.Surjective (Abelianization.map u) := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (commutator (FreeGroup (Fin m))) z
    obtain ⟨a,rfl⟩ := hu x
    exact ⟨Abelianization.of a,rfl⟩
  have hm : Function.Surjective (Abelianization.map D.presentation.m) := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (commutator D.presentation.GroupOf) z
    obtain ⟨a,ha⟩ := D.presentation.full_meridians x
    exact ⟨Abelianization.of a,ha⟩
  have he : Abelianization.map (u.comp D.presentation.m) =
      (Abelianization.map u).comp (Abelianization.map D.presentation.m) := by
    apply MonoidHom.ext
    intro z
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (commutator (FreeGroup (Fin m))) z
    rfl
  have hb := ab_hopfian (u.comp D.presentation.m) (by rw [he]; exact hs.comp hm)
  refine ⟨⟨?_,hs⟩,hb⟩
  intro x y h
  obtain ⟨a,rfl⟩ := hm x
  obtain ⟨b,rfl⟩ := hm y
  rw [he] at hb
  exact congrArg (Abelianization.map D.presentation.m) (hb.1 h)

theorem epi_stages {u : D.presentation.GroupOf →* FreeGroup (Fin m)}
    (hu : Function.Surjective u) : Stages u := by
  have h : Stages (u.comp D.presentation.m) := by
    intro n
    induction n with
    | zero =>
      have hz (x : Stage (FreeGroup (Fin m)) 0) : x = 1 := by
        obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral (FreeGroup (Fin m)) 0) x
        exact Wirtinger.quot_zero a
      exact ⟨fun x y _ => (hz x).trans (hz y).symm,fun y => ⟨1,(map_one _).trans (hz y).symm⟩⟩
    | succ n ih =>
      cases n with
      | zero => exact Stallings.at_one _ (D.epi_ab hu).2
      | succ n => exact raise_stage _ (Nat.succ_pos _) (MulEquiv.refl _) ih
  intro n
  have he : onStage (u.comp D.presentation.m) n =
      (onStage u n).comp (onStage D.presentation.m n) := by
    apply MonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral (FreeGroup (Fin m)) n) x
    rfl
  have hb := h n
  rw [he] at hb
  constructor
  · intro x y hy
    obtain ⟨a,rfl⟩ := D.presentation.stage_surjective n x
    obtain ⟨b,rfl⟩ := D.presentation.stage_surjective n y
    exact congrArg (onStage D.presentation.m n) (hb.1 hy)
  intro y
  obtain ⟨a,ha⟩ := hb.2 y
  exact ⟨onStage D.presentation.m n a,ha⟩

/-- Every epimorphism to the free group of the component rank kills the
preferred longitudes. A component character separates its meridian from 1. -/
theorem epi_longitude {u : D.presentation.GroupOf →* FreeGroup (Fin m)}
    (hu : Function.Surjective u) (i : Fin m) : u (D.presentation.longitude i) = 1 := by
  obtain ⟨χ,hx,hy⟩ := D.preferred_character i
  let e := MulEquiv.ofBijective (Abelianization.map u) (D.epi_ab hu).1
  let t := (Abelianization.lift χ).comp (e.symm.toMonoidHom.comp Abelianization.of)
  have he (a : D.presentation.GroupOf) : t (u a) = χ a := by
    change Abelianization.lift χ (e.symm (e (Abelianization.of a))) = _
    rw [e.symm_apply_apply,Abelianization.lift_apply_of]
  have hn : t (u (D.presentation.m (FreeGroup.of i))) ≠ 1 := by rw [he]; exact hx
  have hm : u (D.presentation.m (FreeGroup.of i)) ≠ 1 :=
    fun h => hn (by rw [h,map_one])
  have hf : IsParafree (FreeGroup (Fin m)) m := Fibre.equiv_parafree (MulEquiv.refl _)
  exact cyclic_detection (hf.cyclic_centralizers _ hm) ((D.presentation.peripheral i).map u)
    t hn ((he _).trans hy)

/-- The converse implication on a homology boundary link, including empty links. -/
theorem boundary_vanishing (h : D.HomologyBoundary) : D.presentation.Vanishing := by
  obtain ⟨u,hu⟩ := h
  apply D.presentation.vanishing_iff.mpr
  intro i
  apply Subgroup.mem_iInf.mpr
  intro n
  apply quot_eq_one.mp
  apply (D.epi_stages hu n).1
  rw [onStage_quot,D.epi_longitude hu,map_one,map_one]

end Parafree.Pro.Homology.Orr.Diagram

end
