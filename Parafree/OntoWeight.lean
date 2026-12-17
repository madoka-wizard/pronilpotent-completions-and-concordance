module

public import Parafree.PositiveWeight
import Lean.Elab.Tactic.Omega

/-!
# Normalizing to the least positive value
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

variable {m : ℕ} {a b g t : G} {s : Bool}

namespace Weight

variable (W : Weight T m)

theorem scale (hn : ∃ t ∈ T.H m, 0 < W.val t) :
    ∃ V : Weight T m, V.Onto ∧ ∀ t ∈ T.H m, 0 < W.val t → 0 < V.val t := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ g ∈ T.H m, W.val g = (n:ℤ) := by
    obtain ⟨t,ht,he⟩ := hn
    exact ⟨(W.val t).toNat,by omega,t,ht,by omega⟩
  let d : ℤ := Nat.find hex
  obtain ⟨hpos,t,ht,hd⟩ := Nat.find_spec hex
  have hd' : W.val t = d := hd
  have hdpos : 0 < d := by unfold d;omega
  let f (g : G) := W.val g / d
  have he (g : G) (hg : g ∈ T.H m) : d*f g = W.val g := by
    have hz : W.val g % d = 0 := by
      have hlo := Int.emod_nonneg (W.val g) hdpos.ne'
      have hhi := Int.emod_lt_of_pos (W.val g) hdpos
      by_contra hn
      let k := (W.val g % d).toNat
      have hk : 0 < k := by unfold k;omega
      have hmem : g * (t^(f g))⁻¹ ∈ T.H m :=
        (T.H m).mul_mem hg ((T.H m).inv_mem ((T.H m).zpow_mem ht _))
      have hf : W.val (g * (t^(f g))⁻¹) = (k:ℤ) := by
        rw [W.diff hg ((T.H m).zpow_mem ht _),W.zpow ht,hd',mul_comm,sub_eq_iff_eq_add]
        have he' := Int.emod_add_mul_ediv (W.val g) d
        unfold f k
        omega
      have hmin : Nat.find hex ≤ k := Nat.find_min' hex ⟨hk,_,hmem,hf⟩
      have hlt : (k : ℤ) < d := by unfold k;omega
      unfold d at hlt
      omega
    simpa only [hz,zero_add] using Int.emod_add_mul_ediv (W.val g) d
  let V : Weight T m :=
    { val := f
      mul := fun a ha b hb => by
        apply mul_left_cancel₀ hdpos.ne'
        rw [mul_add,he _ ((T.H m).mul_mem ha hb),he _ ha,he _ hb,W.mul _ ha _ hb]
      ker := fun a ha => by unfold f;rw [W.ker _ ha,Int.zero_ediv] }
  refine ⟨V,⟨t,ht,?_⟩,fun a ha h => ?_⟩
  · change f t = 1
    apply mul_left_cancel₀ hdpos.ne'
    rw [he _ ht,hd',mul_one]
  change 0 < f a
  exact pos_of_mul_pos_right (by rwa [he _ ha]) hdpos.le

theorem has_positive (T : Tower G) {m : ℕ} (h : ∃ g, g ∉ T.N m) :
    ∃ t ∈ T.H m, T.Up false m t := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨a,ha⟩ : ∃ a : G, T.Up false m a := by
    rcases T.up_or_down false hg with h | h <;> exact ⟨_,h⟩
  obtain ⟨n,hn,_,hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.finiteIndex_iff.mp (T.index m)) a
  refine ⟨a^n,hm,?_⟩
  obtain ⟨i,k,hi,hu,hk,hpos⟩ := first_place ha
  have hp (j l : ℕ) : T.deg i (a^l) j = (l:ℤ) * T.deg i a j := by
    induction l with
    | zero => simp [T.deg_one]
    | succ l ih =>
      rw [pow_succ,T.product _ _ ((T.H i).pow_mem (T.le _ hu) _) _ (T.le _ hu),
        Pi.add_apply,ih,Nat.cast_succ,add_mul,one_mul]
  refine ⟨i,hi,(T.N i).pow_mem hu n,?_⟩
  change ∃ k, (∀ j < k, (0 : ℤ) = T.deg i (a^n) j) ∧ 0 < T.deg i (a^n) k
  exact ⟨k,fun j hj => by rw [hp,hk _ hj,mul_zero],by
    rw [hp];exact mul_pos (show 0 < (n : ℤ) by omega) hpos⟩

theorem choose_onto (T : Tower G) (hn : ∃ g, g ∉ T.N m) (S : Finset G)
    (hs : ∀ a ∈ S, a ∈ T.H m ∧ T.Up false m a) :
    ∃ W : Weight T m, W.Onto ∧ ∀ a ∈ S, 0 < W.val a := by
  classical
  obtain ⟨t,ht,hu⟩ := has_positive T hn
  obtain ⟨V,hV⟩ := preserve T m (insert t S) (by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact hu
    exact (hs g hg).2)
  obtain ⟨W,ho,hW⟩ := V.scale ⟨t,ht,hV _ (Finset.mem_insert_self _ _)⟩
  exact ⟨W,ho,fun a ha => hW a (hs a ha).1 (hV a (Finset.mem_insert_of_mem ha))⟩

end Weight

end Parafree.Fractions
