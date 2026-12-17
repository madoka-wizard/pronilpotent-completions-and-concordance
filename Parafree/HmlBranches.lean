module

public import Parafree.HmlDiscrimination
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Lean.Elab.Tactic.Omega

/-!
# A family of substitutions indexed by infinite words
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Revised.Branches

open Family Lamp Surface
open scoped commutatorElement

variable {k α : Type} [Field k]

abbrev Alphabet (α : Type) := Option (List α)
abbrev F (α : Type) := FreeGroup (Alphabet α)

def wordAt (s : ℕ → α) (n : ℕ) : List α := List.ofFn (fun j : Fin n => s j.val)
def axis (α : Type) : F α := FreeGroup.of none
def term (s : ℕ → α) (n : ℕ) : F α :=
  iterBracket (FreeGroup.of (some (wordAt s n))) (axis α) n

def partialWord (s : ℕ → α) : ℕ → F α
  | 0 => 1
  | n+1 => partialWord s n * term s n

theorem limit_word (s : ℕ → α) :
    ∃ x : P (Alphabet α), ∀ i j : ℕ, j ≤ i →
      proj (F α) j x = quot (F α) j (partialWord s i) := by
  have hc : ∀ i, quot (F α) (0+i) (partialWord s i) =
      quot (F α) (0+i) (partialWord s (i+1)) := by
    intro i
    rw [zero_add,partialWord,map_mul,term,quot_eq_one.mpr (iter_depth _ _ _),mul_one]
  simpa only [zero_add] using converge (n := 0) _ hc

def branch (s : ℕ → α) := (limit_word s).choose

def readLetter (w : List α) : Alphabet α → Two
  | none => letters true
  | some v => by
    classical
    exact if v = w then letters false else 1

def readWord (w : List α) : F α →* Two := FreeGroup.lift (readLetter w)

theorem read_axis (w : List α) : readWord w (axis α) = letters true :=
  FreeGroup.lift_apply_of (f := readLetter w) (x := none)

theorem read_found (s : ℕ → α) (n : ℕ) :
    readWord (wordAt s n) (term s n) = iterBracket (letters false) (letters true) n := by
  rw [term,iter_map,read_axis]
  simp [readWord,readLetter]

theorem iter_unit (i : ℕ) : iterBracket (1 : Two) (letters true) i = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterBracket,ih]; simp [commutatorElement_def]

theorem read_absent (s : ℕ → α) (n : ℕ) (w : List α) (h : wordAt s n ≠ w) :
    readWord w (term s n) = 1 := by
  rw [term,iter_map,read_axis]
  simp [readWord,readLetter,h,iter_unit]

theorem read_finite (s : ℕ → α) (w : List α) (m : ℕ) (h : ∀ i < m, wordAt s i ≠ w) :
    readWord w (partialWord s m) = 1 := by
  induction m with
  | zero => rw [partialWord,map_one]
  | succ m ih =>
    rw [partialWord,map_mul,read_absent _ _ _ (h m (Nat.lt_succ_self m)),mul_one]
    exact ih fun i hi => h i (by omega)

theorem distinct_lengths {s t : ℕ → α} {i j : ℕ} (h : i ≠ j) : wordAt s i ≠ wordAt t j := by
  intro he
  apply h
  simpa only [wordAt,List.length_ofFn] using congrArg List.length he

theorem read_longer (s : ℕ → α) (n m : ℕ) (hm : n < m) :
    readWord (wordAt s n) (partialWord s m) = iterBracket (letters false) (letters true) n := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [partialWord,map_mul]
    by_cases h : m = n
    · subst m
      rw [read_finite _ _ n (fun i hi => distinct_lengths hi.ne),one_mul,read_found]
    · rw [ih (by omega),read_absent _ _ _ (distinct_lengths h),mul_one]

def test (w : List α) : P (Alphabet α) →* P Bool := induced (readWord w)

theorem test_self (s : ℕ → α) (n : ℕ) : test (wordAt s n) (branch s) = iterBracket a b n := by
  apply coord_ext
  intro m
  rw [test,proj_induced,branch,(limit_word s).choose_spec (n+m+1) m (by omega),
    onStage_quot,read_longer _ _ _ (by omega)]
  rw [a,b,letter,letter,← iter_map,proj_unit]

theorem test_other (s t : ℕ → α) (n : ℕ) (h : s n ≠ t n) :
    test (wordAt s (n+1)) (branch t) = 1 := by
  have hv (i : ℕ) : wordAt t i ≠ wordAt s (n+1) := by
    by_cases hi : i = n+1
    · subst i
      intro he
      exact h (congrFun (List.ofFn_injective he) (⟨n,by omega⟩ : Fin (n+1))).symm
    · exact distinct_lengths hi
  apply coord_ext
  intro m
  rw [test,proj_induced,branch,(limit_word t).choose_spec m m le_rfl,
    onStage_quot,read_finite _ _ _ (fun i _ => hv i),map_one,map_one]

theorem test_axis (w : List α) : test w (unit (F α) (axis α)) = b := by
  rw [test,induced_unit,read_axis]

end Parafree.Pro.Homology.Revised.Branches
