module

public import Parafree.HmlRibbonGroups
public import Parafree.MagnusExact
import Lean.Elab.Tactic.Omega

/-!
# Every nontrivial subgroup of a finite rank parafree group maps onto the integers
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Revised.Ribbon

open Set Magnus


variable {A G : Type} [Group A] [Group G] {m n : ℕ}

theorem character_of_detection
    (f : A →* (FreeGroup (Fin m) ⧸ lowerCentral (FreeGroup (Fin m)) n))
    (x : A) (hx : f x ≠ 1) :
    ∃ χ : A →* Multiplicative ℤ, ∃ a, χ a ≠ 1 := by
  classical
  choose t ht using fun a => QuotientGroup.mk'_surjective
    (lowerCentral (FreeGroup (Fin m)) n) (f a)
  have hn : t x ∉ lowerCentral (FreeGroup (Fin m)) n :=
    fun h => hx ((ht x).symm.trans ((QuotientGroup.eq_one_iff _).mpr h))
  obtain ⟨u,hu,hx'⟩ := leads_of_not_mem hn
  let P (k : ℕ) := ∃ a, ∃ w : List (Fin m), w.length = k ∧ coeff (t a) w ≠ 0
  have hp : ∃ k, P k := ⟨u.length,x,u,rfl,hx'.nonzero⟩
  let k := Nat.find hp
  have hk : k ≤ n := (Nat.find_min' hp (show P u.length from ⟨x,u,rfl,hx'.nonzero⟩)).trans hu
  have hd (a : A) : Deep (t a) k := by
    intro w hw
    exact not_not.mp fun h => Nat.find_min hp hw ⟨a,w,rfl,h⟩
  obtain ⟨a,w,hw,hne⟩ := Nat.find_spec hp
  have hw' : w.length = k := hw
  have hk' : 0 < k := by
    rw [← hw']
    exact le_of_not_gt fun h => hne (deep_one _ _ h)
  have hmul (b c : A) : coeff (t (b*c)) w = coeff (t b) w + coeff (t c) w := by
    have he : (t (b*c))⁻¹ * (t b * t c) ∈ lowerCentral (FreeGroup (Fin m)) n := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' _ _ = 1
      rw [map_mul,map_inv,map_mul,ht,ht,ht,map_mul,inv_mul_cancel]
    rw [coeff_eq_of_rel he (hw'.le.trans hk)]
    exact coeff_mul_of_deep _ _ (hd b) (hd c) w (by omega)
  exact ⟨MonoidHom.mk' (fun b => Multiplicative.ofAdd (coeff (t b) w))
    (fun b c => congrArg Multiplicative.ofAdd (hmul b c)),a,fun h =>
      hne (congrArg Multiplicative.toAdd h)⟩

theorem subgroup_onto_int (h : IsParafree G m) [Nontrivial A]
    (i : A →* G) (hi : Function.Injective i) :
    ∃ χ : A →* Multiplicative ℤ, Function.Surjective χ := by
  obtain ⟨x,hx⟩ := exists_ne (1 : A)
  have he : i x ∉ ⨅ n, lowerCentral G n := by
    rw [h.1,Subgroup.mem_bot]
    exact fun hv => hx (hi (hv.trans (map_one i).symm))
  rw [Subgroup.mem_iInf,not_forall] at he
  obtain ⟨n,hn⟩ := he
  obtain ⟨e⟩ := h.2 n
  let f := e.toMonoidHom.comp ((QuotientGroup.mk' (lowerCentral G n)).comp i)
  have hf : f x ≠ 1 := by
    intro hz
    exact hn ((QuotientGroup.eq_one_iff _).mp (e.injective (hz.trans (map_one e).symm)))
  obtain ⟨φ,y,hy⟩ := character_of_detection f x hf
  have : Infinite φ.range := by
    apply not_finite_iff_infinite.mp
    intro hfin
    have ht := (isOfFinOrder_iff_eq_one _).mp (isOfFinOrder_of_finite (φ.rangeRestrict y))
    exact hy (congrArg Subtype.val ht)
  let t := (intCyclicMulEquiv (G := φ.range)).symm
  exact ⟨t.toMonoidHom.comp φ.rangeRestrict,t.surjective.comp φ.rangeRestrict_surjective⟩

end Parafree.Pro.Homology.Revised.Ribbon

end

