module

public import Parafree.HmlBoundaryLink
import Lean.Elab.Tactic.Omega

/-!
# Deleting components of a based diagram

The surviving undercrossings keep their order. The arc number on a
surviving component is the number of preceding retained undercrossings.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Orr.Diagram

variable {α : Type} (D : Diagram α) (P : α → Prop) [DecidablePred P]

namespace Deletion

def prefixCount (i : α) : ℕ → ℕ
  | 0 => 0
  | n+1 => prefixCount i n +
      (if h : n < D.count i then if P (D.over i ⟨n,h⟩).1 then 1 else 0 else 0)

theorem monotone (i : α) : Monotone (prefixCount D P i) :=
  monotone_nat_of_le_succ fun n => by rw [prefixCount]; exact Nat.le_add_right _ _

theorem step (i : α) (j : Fin (D.count i)) :
    prefixCount D P i (j.val+1) =
      prefixCount D P i j.val + if P (D.over i j).1 then 1 else 0 := by
  rw [prefixCount,dif_pos j.isLt]

abbrev count (i : Subtype P) := prefixCount D P i.val (D.count i.val)

def arc (a : Arc D.count) (ha : P a.1) : Arc (count D P) :=
  ⟨⟨a.1,ha⟩,⟨prefixCount D P a.1 a.2.val,
    Nat.lt_succ_of_le (monotone D P _ (Nat.le_of_lt_succ a.2.isLt))⟩⟩

theorem exists_crossing (i : Subtype P) (n : ℕ) (hn : n ≤ D.count i.val)
    (k : ℕ) (hk : k < prefixCount D P i.val n) :
    ∃ j : Fin (D.count i.val), P (D.over i.val j).1 ∧ prefixCount D P i.val j.val = k := by
  induction n with
  | zero => exact (Nat.not_lt_zero k hk).elim
  | succ n ih =>
    let j : Fin (D.count i.val) := ⟨n,hn⟩
    rw [show n+1 = j.val+1 from rfl,step] at hk
    by_cases h : k < prefixCount D P i.val n
    · exact ih (Nat.le_of_succ_le hn) h
    refine ⟨j,?_,?_⟩
    · by_contra hc
      rw [if_neg hc,add_zero] at hk
      exact h hk
    · change ¬ k < prefixCount D P i.val j.val at h
      split at hk <;> omega

theorem crossing_unique (i : α) (j k : Fin (D.count i))
    (hj : P (D.over i j).1) (hk : P (D.over i k).1)
    (he : prefixCount D P i j.val = prefixCount D P i k.val) : j = k := by
  rcases lt_trichotomy j.val k.val with h | h | h
  · have h' := monotone D P i (show j.val+1 ≤ k.val from h)
    rw [step,if_pos hj,he] at h'
    omega
  · exact Fin.ext h
  · have h' := monotone D P i (show k.val+1 ≤ j.val from h)
    rw [step,if_pos hk,he] at h'
    omega

def pick (i : Subtype P) (k : Fin (count D P i)) : Fin (D.count i.val) :=
  (exists_crossing D P i _ le_rfl k.val k.isLt).choose

theorem picked (i : Subtype P) (k : Fin (count D P i)) :
    P (D.over i.val (pick D P i k)).1 ∧
    prefixCount D P i.val (pick D P i k).val = k.val :=
  (exists_crossing D P i _ le_rfl k.val k.isLt).choose_spec

end Deletion

open Deletion

/-- Remove every component outside P and all its crossings. -/
abbrev sublink : Diagram (Subtype P) where
  count := Deletion.count D P
  over i k := Deletion.arc D P (D.over i.val (pick D P i k)) (picked D P i k).1
  positive i k := D.positive i.val (pick D P i k)

namespace Deletion

def project : FreeGroup (Arc D.count) →* FreeGroup (Arc (D.sublink P).count) :=
  FreeGroup.lift fun a => if h : P a.1 then FreeGroup.of (arc D P a h) else 1

theorem kept (a : Arc D.count) (h : P a.1) :
    project D P (FreeGroup.of a) = FreeGroup.of (arc D P a h) := by
  rw [project,FreeGroup.lift_apply_of,dif_pos h]

theorem dropped (a : Arc D.count) (h : ¬P a.1) : project D P (FreeGroup.of a) = 1 := by
  rw [project,FreeGroup.lift_apply_of,dif_neg h]

theorem word (i : Subtype P) (n : ℕ) (hn : n ≤ D.count i.val) :
    project D P (D.successive i.val n) =
      (D.sublink P).successive i (prefixCount D P i.val n) := by
  induction n with
  | zero => exact map_one _
  | succ n ih =>
    let j : Fin (D.count i.val) := ⟨n,hn⟩
    rw [successive,dif_pos (show n < D.count i.val from hn),map_mul,ih (Nat.le_of_succ_le hn)]
    change _ * project D P (D.factor i.val j) =
      (D.sublink P).successive i (prefixCount D P i.val (j.val+1))
    rw [step]
    by_cases h : P (D.over i.val j).1
    · have lt : prefixCount D P i.val j.val < count D P i := by
        have h' := monotone D P i j.isLt
        rw [step,if_pos h] at h'
        exact h'
      let k : Fin (count D P i) := ⟨_,lt⟩
      have he : pick D P i k = j :=
        crossing_unique D P i.val _ _ (picked D P i k).1 h (picked D P i k).2
      rw [if_pos h,successive,dif_pos (show prefixCount D P i.val j.val < (D.sublink P).count i from lt)]
      congr 1
      change project D P (D.factor i.val j) = (D.sublink P).factor i k
      rw [factor,map_zpow,kept D P _ h,factor]
      unfold sign sublink
      dsimp only
      simp only [he]
    · rw [if_neg h,add_zero,factor,map_zpow,dropped D P _ h,one_zpow,mul_one]

end Deletion
end Parafree.Pro.Homology.Orr.Diagram

end

noncomputable section

namespace Parafree.Pro.Homology.Orr.Diagram.Deletion

variable {α : Type} [DecidableEq α] (D : Diagram α) (P : α → Prop) [DecidablePred P]

theorem weights (i : Subtype P) :
    ((D.sublink P).weight i).comp (project D P) = D.weight i.val := by
  apply FreeGroup.ext_hom
  intro a
  rw [MonoidHom.comp_apply,weight_of]
  by_cases h : P a.1
  · rw [kept _ _ _ h,weight_of]
    congr 1
    exact if_congr Subtype.ext_iff rfl rfl
  · have hn : a.1 ≠ i.val := fun e => h (e.symm ▸ i.property)
    rw [dropped _ _ _ h,map_one,if_neg hn]
    rfl

theorem writhe (i : Subtype P) : (D.sublink P).self i = D.self i.val := by
  rw [← weight_last,← weight_last,← weights D P i,MonoidHom.comp_apply,word D P i _ le_rfl]

theorem first (i : Subtype P) :
    project D P (FreeGroup.of (D.presentation.first i.val)) =
      FreeGroup.of ((D.sublink P).presentation.first i) := by
  rw [kept D P _ i.property]
  rfl

theorem last (i : Subtype P) :
    project D P (FreeGroup.of (D.presentation.last i.val)) =
      FreeGroup.of ((D.sublink P).presentation.last i) := by
  rw [kept D P _ i.property]
  rfl

theorem longitudeWord (i : Subtype P) :
    project D P (D.presentation.longitudeWord i.val) =
      (D.sublink P).presentation.longitudeWord i := by
  rw [Wirtinger.longitudeWord,Wirtinger.longitudeWord,map_mul,map_zpow,first]
  change _ ^ (-D.self i.val) * project D P (D.successive i.val (D.count i.val)) =
    _ ^ (-(D.sublink P).self i) * _
  rw [writhe,word D P i _ le_rfl]
  rfl

abbrev label := (D.sublink P).presentation.arc.comp (project D P)

theorem relation (a : Arc D.count) :
    label D P (FreeGroup.of a) = label D P (D.presentation.conjugate a) := by
  rw [Wirtinger.conjugate,MonoidHom.comp_apply,MonoidHom.comp_apply,map_mul (project D P),
    map_mul (project D P),map_inv (project D P)]
  by_cases h : P a.1
  · let i : Subtype P := ⟨a.1,h⟩
    have hw : project D P (D.presentation.word a) =
        (D.sublink P).presentation.word (arc D P a h) :=
      word D P i a.2.val (Nat.le_of_lt_succ a.2.isLt)
    change _ = (D.sublink P).presentation.arc
      ((project D P (D.presentation.word a))⁻¹ *
        project D P (FreeGroup.of (D.presentation.first i.val)) * _)
    rw [kept D P a h,hw,first]
    exact (D.sublink P).presentation.relation (Or.inl ⟨arc D P a h,rfl⟩)
  · rw [dropped D P a h,dropped D P _ (show ¬P (D.presentation.first
        (D.presentation.comp a)).1 from h),mul_one,inv_mul_cancel]

theorem closes (i : α) : label D P (FreeGroup.of (D.presentation.last i)) =
    label D P (FreeGroup.of (D.presentation.first i)) := by
  by_cases h : P i
  · let j : Subtype P := ⟨i,h⟩
    change label D P (FreeGroup.of (D.presentation.last j.val)) =
      label D P (FreeGroup.of (D.presentation.first j.val))
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,last,first]
    exact (D.sublink P).presentation.join j
  · rw [MonoidHom.comp_apply,MonoidHom.comp_apply,
      dropped D P _ (show ¬P (D.presentation.last i).1 from h),
      dropped D P _ (show ¬P (D.presentation.first i).1 from h)]

def onGroup : D.presentation.GroupOf →* (D.sublink P).presentation.GroupOf :=
  QuotientGroup.lift _ (label D P) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨a,rfl⟩|⟨i,rfl⟩)
    · apply MonoidHom.mem_ker.mpr
      rw [map_mul,map_inv,inv_mul_eq_one]
      exact relation D P a
    · apply MonoidHom.mem_ker.mpr
      rw [map_mul,map_inv,inv_mul_eq_one]
      exact closes D P i)

theorem on_longitude (i : Subtype P) :
    onGroup D P (D.presentation.longitude i.val) = (D.sublink P).presentation.longitude i :=
  congrArg (D.sublink P).presentation.arc (longitudeWord D P i)

theorem on_meridian (i : Subtype P) :
    onGroup D P (D.presentation.m (FreeGroup.of i.val)) =
      (D.sublink P).presentation.m (FreeGroup.of i) := by
  rw [Wirtinger.m_of,Wirtinger.m_of]
  exact congrArg (D.sublink P).presentation.arc (first D P i)

end Parafree.Pro.Homology.Orr.Diagram.Deletion

end

noncomputable section

namespace Parafree.Pro.Homology.Orr.Diagram

variable {α : Type} [LinearOrder α] [Finite α] (D : Diagram α)

theorem sublink_vanishing (P : α → Prop) [DecidablePred P]
    (h : D.presentation.Vanishing) : (D.sublink P).presentation.Vanishing := by
  apply (D.sublink P).presentation.vanishing_iff.mpr
  intro i
  apply Subgroup.mem_iInf.mpr
  intro n
  rw [← Deletion.on_longitude]
  exact lower_map (Deletion.onGroup D P) n (D.presentation.trivial_longitude h i.val n)

end Parafree.Pro.Homology.Orr.Diagram

end
