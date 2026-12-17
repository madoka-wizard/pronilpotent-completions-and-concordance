module

public import Parafree.SeriesSystem
import Lean.Elab.Tactic.Omega

/-!
# The first nonzero degree and its sign
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

namespace Tower

variable {i j m : ℕ} {a b g t : G} {s : Bool}

def Up (T : Tower G) (s : Bool) (m : ℕ) (g : G) : Prop :=
  ∃ i < m, g ∈ T.N i ∧ 0 < sign s (toLex (T.deg i g))

theorem Up.mono (h : T.Up s i g) (hi : i ≤ m) : T.Up s m g := by
  obtain ⟨j,hj,hg,hu⟩ := h
  exact ⟨j,hj.trans_le hi,hg,hu⟩

theorem Up.not_mem (h : T.Up s m g) : g ∉ T.N m := by
  obtain ⟨i,hi,hg,hu⟩ := h
  intro he
  rw [(T.ker _ _ (T.le _ hg)).mpr (T.antitone hi he),toLex_zero,sign_zero] at hu
  exact lt_irrefl _ hu

theorem Up.flip (h : T.Up s m g) : T.Up (!s) m g⁻¹ := by
  obtain ⟨i,hi,hg,hu⟩ := h
  refine ⟨i,hi,(T.N i).inv_mem hg,?_⟩
  rw [T.deg_inv (T.le _ hg),toLex_neg]
  cases s <;> simpa [sign] using hu

theorem Up.conjugate (h : T.Up s m g) (ht : t ∈ T.H m) :
    T.Up s m (t*g*t⁻¹) := by
  obtain ⟨i,hi,hg,hu⟩ := h
  have hh := T.desc hi.le ht
  have hk := T.le i hg
  refine ⟨i,hi,(T.core_normal _).conj_mem _ hg _,?_⟩
  rw [T.product _ _ ((T.H i).mul_mem hh hk) _ ((T.H i).inv_mem hh),
    T.product _ _ hh _ hk,T.deg_inv hh,add_right_comm,add_neg_cancel,zero_add]
  exact hu

theorem Up.transfer (h : T.Up s m a) (he : a*b⁻¹ ∈ T.N m) : T.Up s m b := by
  obtain ⟨i,hi,ha,hu⟩ := h
  have hm := T.antitone hi.le he
  have hb := (T.N i).inv_mem_iff.mp (((T.N i).mul_mem_cancel_left ha).mp hm)
  rw [(T.deg_eq (T.le _ ha) (T.le _ hb)).mpr (T.antitone hi he)] at hu
  exact ⟨_,hi,hb,hu⟩

theorem up_or_down (T : Tower G) (s : Bool) (hn : g ∉ T.N m) :
    T.Up s m g ∨ T.Up s m g⁻¹ := by
  induction m with
  | zero => exact False.elim (hn (by rw [T.start];exact Subgroup.mem_top _))
  | succ m ih =>
    by_cases hg : g ∈ T.N m
    · have hne : sign s (toLex (T.deg m g)) ≠ 0 := by
        rw [ne_eq,sign_eq_zero]
        exact fun e => hn ((T.ker _ _ (T.le _ hg)).mp (toLex.injective e))
      rcases lt_or_gt_of_ne hne with h|h
      · right
        refine ⟨m,Nat.lt_succ_self m,(T.N m).inv_mem hg,?_⟩
        rw [T.deg_inv (T.le _ hg),toLex_neg]
        cases s <;> simp only [sign,Bool.false_eq_true,↓reduceIte,neg_neg,neg_pos,neg_neg_iff_pos] at * <;> exact h
      exact Or.inl ⟨m,Nat.lt_succ_self m,hg,h⟩
    exact (ih hg).imp (·.mono (Nat.le_succ m)) (·.mono (Nat.le_succ m))

end Tower

end Parafree.Fractions
