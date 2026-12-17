module

public import Parafree.MagnusDepth
public import Parafree.Lyndon
public import Parafree.CommutatorWeights
import Lean.Elab.Tactic.Omega

/-!
# Leading Lyndon words of Magnus expansions
-/

@[expose] public section

namespace Parafree.Magnus

universe u

open scoped commutatorElement

variable {α : Type u} [LinearOrder α] {x y : FreeGroup α} {a b : List α}

structure Leads (x : FreeGroup α) (a : List α) : Prop where
  word : Lyndon a
  mem : x ∈ weight (FreeGroup α) a.length
  nonzero : coeff x a ≠ 0
  least : ∀ c : List α, c.length = a.length → coeff x c ≠ 0 → a ≤ c

theorem leads_letter (i : α) : Leads (FreeGroup.of i) [i] := by
  refine ⟨lyndon_singleton i, Subgroup.mem_top _, by simp [coeff_of], ?_⟩
  intro c _ hc
  by_cases h : c = [i]
  · exact h.ge
  simp [coeff_of,h] at hc

theorem Leads.deep (h : Leads x a) : Deep x a.length :=
  (deep_of_mem h.mem).mono (by omega)

theorem Leads.len (h : Leads x a) {w : List α} (hw : coeff x w ≠ 0) : a.length ≤ w.length :=
  le_of_not_gt (fun hl => hw (h.deep w hl))

theorem Leads.zpow (hx : Leads x a) {k : ℤ} (hk : k ≠ 0) : Leads (x ^ k) a := by
  refine ⟨hx.word, Subgroup.zpow_mem _ hx.mem _, ?_, ?_⟩
  · rw [hx.deep.coeff_zpow k a le_rfl]
    exact mul_ne_zero hk hx.nonzero
  · intro c hc h
    rw [hx.deep.coeff_zpow k c hc.le] at h
    exact hx.least c hc (right_ne_zero_of_mul h)

/-- A split with a nonzero contribution must use the prescribed lengths. -/
theorem Leads.split (hx : Leads x a) (hy : Leads y b) {u v : List α}
    (hu : coeff x u ≠ 0) (hv : coeff y v ≠ 0)
    (hl : (u ++ v).length = a.length + b.length) :
    u.length = a.length ∧ v.length = b.length := by
  rw [List.length_append] at hl
  have := hx.len hu
  have := hy.len hv
  omega

theorem Leads.conv_lt (hx : Leads x a) (hy : Leads y b) {w : List α}
    (hl : w.length = a.length + b.length) (h : w < a ++ b) :
    conv (coeff x) (coeff y) w = 0 := by
  apply conv_vanish
  rintro u v rfl
  by_contra hn
  have hu := left_ne_zero_of_mul hn
  have hv := right_ne_zero_of_mul hn
  obtain ⟨e,f⟩ := hx.split hy hu hv hl
  exact h.not_ge (lex_append_mono (hx.least _ e hu) e.symm (hy.least _ f hv))

theorem Leads.conv_self (hx : Leads x a) (hy : Leads y b) :
    conv (coeff x) (coeff y) (a ++ b) = coeff x a * coeff y b := by
  apply conv_split
  intro u v he hn
  by_contra h
  have e := (hx.split hy (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
    (by rw [he,List.length_append])).1
  exact hn ((List.append_eq_append_iff_of_size_eq_left e).mp he).1

theorem Leads.bracket (hx : Leads x a) (hy : Leads y b) (hlt : a < b) :
    Leads ⁅x,y⁆ (a ++ b) := by
  have hr := hx.word.rotate hy.word hlt
  refine ⟨hx.word.join hy.word hlt, ?_, ?_, ?_⟩
  · rw [List.length_append]
    exact weight_commutator hx.mem hy.mem
  · rw [coeff_commutator hx.deep hy.deep _ (by simp), hx.conv_self hy,
      hy.conv_lt hx (by simp [Nat.add_comm]) hr, sub_zero]
    exact mul_ne_zero hx.nonzero hy.nonzero
  · intro c hc hn
    rw [List.length_append] at hc
    by_contra! h
    rw [coeff_commutator hx.deep hy.deep c hc.le,
      hx.conv_lt hy hc h, hy.conv_lt hx (hc.trans (Nat.add_comm _ _)) (h.trans hr),
      sub_zero] at hn
    exact hn rfl

theorem Leads.unique_of_comm (hx : Leads x a) (hy : Leads y b)
    (hc : ⁅x,y⁆ ∈ lowerCentral (FreeGroup α) (a.length + b.length)) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim ((hx.bracket hy h).nonzero
      (deep_of_mem hc _ (by simp)))
  · exact h
  · have hc' : ⁅y,x⁆ ∈ lowerCentral (FreeGroup α) (b.length + a.length) := by
      rw [Nat.add_comm, ← commutatorElement_inv]
      exact Subgroup.inv_mem _ hc
    exact False.elim ((hy.bracket hx h).nonzero
      (deep_of_mem hc' _ (by simp)))

def Later (y : FreeGroup α) (a : List α) : Prop :=
  y ∈ weight (FreeGroup α) a.length ∧
  ∀ c : List α, c.length = a.length → c ≤ a → coeff y c = 0

theorem later_of_mem {n : ℕ} (hy : y ∈ lowerCentral (FreeGroup α) n)
    (h : a.length ≤ n) : Later y a :=
  ⟨Subgroup.lowerCentralSeries_antitone ⊤ (show a.length-1 ≤ n by omega) hy,
    fun c hc _ => deep_of_mem hy c (by omega)⟩

theorem Leads.mul_right (hx : Leads x a) (h : Later y a) : Leads (x*y) a := by
  refine ⟨hx.word,Subgroup.mul_mem _ hx.mem h.1,?_,?_⟩
  · rw [coeff_mul_of_deep _ _ hx.deep (deep_one y) _ (by omega),h.2 a rfl le_rfl,add_zero]
    exact hx.nonzero
  · intro c hc hn
    by_contra! hlt
    rw [coeff_mul_of_deep _ _ hx.deep (deep_one y) _ (by omega),
      h.2 c hc hlt.le,add_zero] at hn
    exact hlt.not_ge (hx.least c hc hn)

theorem Leads.mul_left (hy : Leads y b) (h : Later x b) : Leads (x*y) b := by
  refine ⟨hy.word,Subgroup.mul_mem _ h.1 hy.mem,?_,?_⟩
  · rw [coeff_mul_of_deep _ _ (deep_one x) hy.deep _ (by omega),h.2 b rfl le_rfl,zero_add]
    exact hy.nonzero
  · intro c hc hn
    by_contra! hlt
    rw [coeff_mul_of_deep _ _ (deep_one x) hy.deep _ (by omega),
      h.2 c hc hlt.le,zero_add] at hn
    exact hlt.not_ge (hy.least c hc hn)

theorem Leads.later (hy : Leads y b) (h : a.length < b.length ∨
    a.length = b.length ∧ a < b) : Later y a := by
  refine ⟨weight_mono _ (by omega : a.length ≤ b.length) hy.mem, ?_⟩
  intro c hc hca
  rcases h with hl | ⟨hl,hab⟩
  · exact hy.deep c (by omega)
  by_contra hn
  exact hab.not_ge ((hy.least c (hc.trans hl) hn).trans hca)

theorem Leads.mul (hx : Leads x a) (hy : Leads y b) (h : a ≠ b) :
    Leads (x*y) a ∨ Leads (x*y) b := by
  rcases lt_trichotomy a.length b.length with hl | hl | hl
  · exact Or.inl (hx.mul_right (hy.later (Or.inl hl)))
  · rcases h.lt_or_gt with hlt | hlt
    · exact Or.inl (hx.mul_right (hy.later (Or.inr ⟨hl,hlt⟩)))
    exact Or.inr (hy.mul_left (hx.later (Or.inr ⟨hl.symm,hlt⟩)))
  exact Or.inr (hy.mul_left (hx.later (Or.inl hl)))

end Parafree.Magnus
