module

public import Parafree.Configurations
public import Mathlib.GroupTheory.Finiteness
import Lean.Elab.Tactic.Omega

/-!
# The active coordinates have finitely many orbits
-/

@[expose] public section

namespace Parafree.Almost.World

universe u v w z

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {I : Type w} [MulAction G I] {Z : Type z}

variable (W : World G V I Z) {H L : Subgroup G} {x y : V} {i : I}


def spread (H : Subgroup G) (J : Set I) := {i | ∃ g ∈ H, ∃ j ∈ J, g • j = i}

theorem mem_spread {J : Set I} (hi : i ∈ J) : i ∈ spread H J :=
  ⟨1,H.one_mem,i,hi,one_smul _ _⟩

theorem spread_smul {J : Set I} {g : G} (hg : g ∈ H) (hi : i ∈ spread H J) :
    g • i ∈ spread H J := by
  obtain ⟨k,hk,j,hj,rfl⟩ := hi
  exact ⟨g*k,H.mul_mem hg hk,j,hj,mul_smul _ _ _⟩

theorem spread_mono {J J' : Set I} (h : H ≤ L) (hs : J ⊆ J') :
    spread H J ⊆ spread L J' := by
  rintro i ⟨g,hg,j,hj,rfl⟩
  exact ⟨g,h hg,j,hs hj,rfl⟩

theorem spread_active (H : Subgroup G) : spread H (W.active H) = W.active H := by
  refine Set.Subset.antisymm ?_ (fun _ => mem_spread)
  rintro i ⟨g,hg,j,hj,rfl⟩
  exact W.active_smul hg hj

theorem covered_by_generators {S : Set G} (hs : Subgroup.closure S = H) :
    W.active H ⊆ spread H (⋃ g ∈ S, W.changes (g • W.base) W.base) := by
  let J := ⋃ g ∈ S, W.changes (g • W.base) W.base
  rintro i ⟨g,hg,hi⟩
  rw [← hs] at hg
  induction hg using Subgroup.closure_induction generalizing i with
  | one =>
    rw [one_smul] at hi
    exact False.elim (hi rfl)
  | mem g hg => exact mem_spread (Set.mem_biUnion hg hi)
  | mul g k hg _ ih ik =>
    rw [mul_smul] at hi
    by_cases h : i ∈ W.changes (g • W.base) W.base
    · exact ih h
    have he : i ∈ W.changes (g • (k • W.base)) (g • W.base) :=
      fun e => hi (e.trans (not_not.mp h))
    rw [W.changes_translate] at he
    obtain ⟨j,hj,rfl⟩ := he
    exact spread_smul (show g ∈ H by rwa [← hs]) (ik hj)
  | inv g hg ih =>
    have he : g • i ∈ W.changes (g • W.base) W.base := by
      intro e
      exact hi (((W.move g _ _ i).mp (by rwa [smul_inv_smul])).symm)
    have h := spread_smul (H.inv_mem (show g ∈ H by rwa [← hs])) (ih he)
    rwa [inv_smul_smul] at h

theorem finite_generators (h : H.FG) :
    ∃ J : Finset I, W.active H = spread H (↑J : Set I) := by
  classical
  obtain ⟨S,hs⟩ := h
  let J := ⋃ g ∈ S, W.changes (g • W.base) W.base
  have hf : J.Finite := S.finite_toSet.biUnion fun g _ => W.finite _ _
  refine ⟨hf.toFinset,?_⟩
  rw [hf.coe_toFinset]
  apply Set.Subset.antisymm (W.covered_by_generators hs)
  intro i hi
  rw [← W.spread_active H]
  apply spread_mono le_rfl _ hi
  intro j hj
  obtain ⟨g,hg,h'⟩ := Set.mem_iUnion₂.mp hj
  exact ⟨g,by rw [← hs]; exact Subgroup.subset_closure hg,h'⟩

end Parafree.Almost.World
