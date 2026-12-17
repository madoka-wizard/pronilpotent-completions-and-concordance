module

public import Parafree.Active
import Lean.Elab.Tactic.Omega

/-!
# Subgroups minimizing the number of active orbits
-/

@[expose] public section

namespace Parafree.Almost.World

universe u v w z

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {I : Type w} [MulAction G I] {Z : Type z}

variable (W : World G V I Z) {H L : Subgroup G} {x y : V} {i : I}


def Suitable (H : Subgroup G) : Prop :=
  ∀ L : Subgroup G, H ≤ L → L.FG → W.active L = spread L (W.active H) →
    ∀ g ∈ L, ∀ i ∈ W.active H, g • i ∈ W.active H → g ∈ H

theorem suitable_bot : W.Suitable ⊥ := by
  rintro L _ _ _ g _ i ⟨k,hk,hi⟩ _
  rw [Subgroup.mem_bot] at hk
  rw [hk,one_smul] at hi
  exact False.elim (hi rfl)

theorem spread_spread {J : Set I} (h : H ≤ L) :
    spread L (spread H J) = spread L J := by
  apply Set.Subset.antisymm
  · rintro i ⟨g,hg,j,⟨k,hk,t,ht,rfl⟩,rfl⟩
    exact ⟨g*k,L.mul_mem hg (h hk),t,ht,mul_smul _ _ _⟩
  exact spread_mono le_rfl (fun _ => mem_spread)

theorem spread_erase {J : Finset I} [DecidableEq I] {i j : I} (hi : i ∈ J)
    (hj : j ∈ J) (hn : i ≠ j) {g : G} (hg : g ∈ L) (he : g • j = i) :
    spread L (↑(J.erase i) : Set I) = spread L (↑J : Set I) := by
  refine Set.Subset.antisymm (spread_mono le_rfl (Finset.erase_subset _ _)) ?_
  rintro t ⟨k,hk,a,ha,rfl⟩
  apply spread_smul hk
  rcases eq_or_ne a i with rfl | h
  · exact ⟨g,hg,j,Finset.mem_erase.mpr ⟨hn.symm,hj⟩,he⟩
  exact mem_spread (Finset.mem_erase.mpr ⟨h,ha⟩)

theorem suitable_exists (hH : H.FG) :
    ∃ U : Subgroup G, H ≤ U ∧ U.FG ∧ W.Suitable U := by
  classical
  let P (n : ℕ) := ∃ (U : Subgroup G) (J : Finset I), H ≤ U ∧ U.FG ∧
    W.active U = spread U (↑J : Set I) ∧ J.card = n
  have hex : ∃ n, P n := by
    obtain ⟨J,hJ⟩ := W.finite_generators hH
    exact ⟨_,H,J,le_rfl,hH,hJ,rfl⟩
  obtain ⟨U,J,hu,hfg,hJ,he⟩ := Nat.find_spec hex
  refine ⟨U,hu,hfg,?_⟩
  intro L hle hL hem g hg i hi hgi
  rw [hJ] at hi hgi hem
  rw [spread_spread hle] at hem
  obtain ⟨a,ha,j,hj,rfl⟩ := hi
  obtain ⟨b,hb,k,hk,e⟩ := hgi
  let t := b⁻¹*g*a
  have ht : t ∈ L := L.mul_mem (L.mul_mem (L.inv_mem (hle hb)) hg) (hle ha)
  have heq : t • j = k := by
    unfold t
    rw [mul_smul,mul_smul,← e,inv_smul_smul]
  rcases eq_or_ne k j with rfl | hn
  · have et : t = 1 := W.free k (heq.trans (one_smul _ _).symm)
    have eg : g = b * a⁻¹ := by
      rw [show t = b⁻¹*g*a from rfl, mul_assoc,inv_mul_eq_one] at et
      exact eq_mul_inv_iff_mul_eq.mpr et.symm
    rw [eg]
    exact U.mul_mem hb (U.inv_mem ha)
  have hc : (J.erase k).card < Nat.find hex := by
    rw [← he]
    exact Finset.card_erase_lt_of_mem hk
  exact False.elim (Nat.find_min hex hc ⟨L,_,hu.trans hle,hL,
    hem.trans (spread_erase hk hj hn ht heq).symm,rfl⟩)

end Parafree.Almost.World
