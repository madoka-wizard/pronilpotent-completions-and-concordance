module

public import Parafree.RationalTower
import Mathlib.Tactic.Choose
import Lean.Elab.Tactic.Omega

/-!
# Indicability and virtual commutativity of the finite stages
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G]


def VirtAb (G : Type u) [Group G] : Prop :=
  ∃ A : Subgroup G, A.FiniteIndex ∧ ∀ x ∈ A, ∀ y ∈ A, x*y = y*x

namespace Tower

variable (T : Tower G) {i j : ℕ}

theorem deg_one (i : ℕ) : T.deg i 1 = 0 :=
  (T.ker _ _ (T.H i).one_mem).mpr (T.N _).one_mem

theorem deg_inv {x : G} (hx : x ∈ T.H i) : T.deg i x⁻¹ = -T.deg i x := by
  have he := T.product _ _ ((T.H i).inv_mem hx) _ hx
  rw [inv_mul_cancel,deg_one] at he
  exact eq_neg_of_add_eq_zero_left he.symm

theorem deg_eq {x y : G} (hx : x ∈ T.H i) (hy : y ∈ T.H i) :
    T.deg i x = T.deg i y ↔ x*y⁻¹ ∈ T.N (i+1) := by
  rw [← T.ker i _ ((T.H i).mul_mem hx ((T.H i).inv_mem hy)),
    T.product _ _ hx _ ((T.H i).inv_mem hy),T.deg_inv hy,
    ← sub_eq_add_neg,sub_eq_zero]

theorem deg_fiber (hij : i < j) {x y : G} (hy : y ∈ T.H i)
    (he : QuotientGroup.mk' (T.N j) x = QuotientGroup.mk' (T.N j) y) :
    x ∈ T.H i ∧ T.deg i x = T.deg i y := by
  have hx : x*y⁻¹ ∈ T.N j := (QuotientGroup.eq_one_iff _).mp
    (by change QuotientGroup.mk' (T.N j) (x*y⁻¹) = 1; rw [map_mul,map_inv,he,mul_inv_cancel])
  have hm : x ∈ T.H i := by
    simpa using (T.H i).mul_mem (T.le _ (T.antitone hij.le hx)) hy
  exact ⟨hm,(T.deg_eq hm hy).mpr (T.antitone hij hx)⟩

theorem indicable (j : ℕ) : Indicable (G ⧸ T.N j) := by
  classical
  intro B hB
  let q := QuotientGroup.mk' (T.N j)
  let A := B.comap q
  have hs : ∃ k, ¬ A ≤ T.N k := by
    refine ⟨j,fun hh => hB ((Subgroup.eq_bot_iff_forall _).mpr ?_)⟩
    intro x hx
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (T.N j) x
    exact (QuotientGroup.eq_one_iff _).mpr (hh hx)
  let k := Nat.find hs
  have hk : ¬ A ≤ T.N k := Nat.find_spec hs
  have hk' : k ≤ j := by
    by_contra! h
    apply hk
    have hh : ¬ A ≤ T.N j := by
      intro hh
      apply hB
      apply (Subgroup.eq_bot_iff_forall _).mpr
      intro x hx
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (T.N j) x
      exact (QuotientGroup.eq_one_iff _).mpr (hh hx)
    exact False.elim (Nat.not_le.mpr h (Nat.find_min' hs hh))
  have hk0 : k ≠ 0 := fun e => hk (by rw [e,T.start];exact le_top)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hi' : i < k := by omega
  have hs' : A ≤ T.H i :=
    le_trans (not_not.mp (Nat.find_min hs hi')) (T.le _)
  rw [hi] at hk hk'
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hk
  choose s hq using QuotientGroup.mk'_surjective (T.N j)
  have hmem {y} (hy : y ∈ B) : s y ∈ T.H i :=
    hs' (show s y ∈ A from (Subgroup.mem_comap.mpr (by rw [show q (s y) = y from hq y]; exact hy)))
  have ht : T.deg i x ≠ 0 := fun e => hx' ((T.ker _ _ (hs' hx)).mp e)
  obtain ⟨n,hn⟩ := Function.ne_iff.mp ht
  refine ⟨fun y => T.deg i (s y) n,?_,q x,hx,?_⟩
  · intro y hy z hz
    have hh := (T.deg_fiber hk' ((T.H i).mul_mem (hmem hy) (hmem hz))
      (x := s (y*z)) (by rw [map_mul,hq,hq,hq])).2
    dsimp only
    rw [hh,T.product _ _ (hmem hy) _ (hmem hz),Pi.add_apply]
  dsimp only
  rw [(T.deg_fiber hk' (hs' hx) (hq (q x))).2]
  exact hn

theorem virtAb_of_kernel {Q : Type v} [Group Q] (f : G →* Q)
    (hs : Function.Surjective f) (hn : T.N (i+1) ≤ f.ker) : VirtAb Q := by
  refine ⟨(T.H i).map f,?_,?_⟩
  · exact Subgroup.finiteIndex_iff.mpr (ne_zero_of_dvd_ne_zero
      (Subgroup.finiteIndex_iff.mp (T.index i)) ((T.H i).index_map_dvd hs))
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := Subgroup.mem_map.mp hy
  have ht : a*b*(b*a)⁻¹ ∈ T.N (i+1) :=
    (T.deg_eq ((T.H i).mul_mem ha hb) ((T.H i).mul_mem hb ha)).mp
      (by rw [T.product _ _ ha _ hb,T.product _ _ hb _ ha,add_comm])
  have he := MonoidHom.mem_ker.mp (hn ht)
  rwa [map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul] at he

theorem virtAb (i : ℕ) : VirtAb (G ⧸ T.N i) := by
  refine T.virtAb_of_kernel (i := i) _ (QuotientGroup.mk'_surjective (T.N i)) ?_
  rw [QuotientGroup.ker_mk']
  exact T.antitone (Nat.le_succ i)

end Tower

end Parafree.Fractions
