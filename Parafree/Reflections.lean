module

public import Parafree.Special
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Pi
import Lean.Elab.Tactic.Omega

/-!
# An integral representation of the signed edge labels

There are two coordinates per label. Each reflection replaces one
coordinate with three times the sum over its noncommuting neighbors
minus that coordinate. The coefficient three keeps the inequalities
strict even at an isolated label with only its opposite as a neighbor.
-/

@[expose] public section

noncomputable section

namespace Parafree.Special

universe u

abbrev Space (α : Type u) := Dir α → ℤ

abbrev Moves (α : Type u) := (Module.End ℤ (Space α))ˣ

namespace Graph

variable {α : Type u} (Γ : Graph α)

def clash (i j : Dir α) := i ≠ j ∧ ¬ Γ.adj i.1 j.1

theorem clash_sym {i j : Dir α} (h : Γ.clash i j) : Γ.clash j i :=
  ⟨Ne.symm h.1,fun e => h.2 (Γ.sym e)⟩

theorem clash_flip (i : Dir α) : Γ.clash i (flip i) :=
  ⟨Ne.symm (flip_ne i), Γ.loopless i.1⟩

variable [Finite α]

def neighbors (i : Dir α) : Finset (Dir α) := by
  classical
  let _ := Fintype.ofFinite (Dir α)
  exact Finset.univ.filter (Γ.clash i)

@[simp] theorem mem_neighbors {i j : Dir α} : j ∈ Γ.neighbors i ↔ Γ.clash i j := by
  classical
  simp [neighbors]

def total (i : Dir α) (x : Space α) : ℤ := ∑ j ∈ Γ.neighbors i, x j

def reflect (i : Dir α) : Module.End ℤ (Space α) := by
  classical
  let f (x : Space α) (j : Dir α) := if j = i then 3 * Γ.total i x - x i else x j
  have ha (x y : Space α) : f (x + y) = f x + f y := by
    funext j
    by_cases h : j = i
    · simp only [f,h,if_true,total,Pi.add_apply,Finset.sum_add_distrib]
      omega
    · simp [f,h]
  exact (AddMonoidHom.mk' f ha).toIntLinearMap

theorem reflect_same (i : Dir α) (x : Space α) :
    Γ.reflect i x i = 3 * Γ.total i x - x i := by
  classical
  exact if_pos rfl

theorem reflect_other {i j : Dir α} (h : j ≠ i) (x : Space α) :
    Γ.reflect i x j = x j := by
  classical
  exact if_neg h

theorem total_unchanged {i j : Dir α} (h : ¬ Γ.clash i j) (x : Space α) :
    Γ.total i (Γ.reflect j x) = Γ.total i x := by
  apply Finset.sum_congr rfl
  intro l hl
  have hc := Γ.mem_neighbors.mp hl
  exact Γ.reflect_other (i := j) (j := l) (fun he => h (he ▸ hc)) x

theorem reflect_twice (i : Dir α) : Γ.reflect i * Γ.reflect i = 1 := by
  apply LinearMap.ext
  intro x
  funext j
  change Γ.reflect i (Γ.reflect i x) j = x j
  by_cases h : j = i
  · subst j
    rw [Γ.reflect_same, Γ.total_unchanged (fun hc => hc.1 rfl), Γ.reflect_same]
    exact sub_sub_cancel _ _
  · rw [Γ.reflect_other h, Γ.reflect_other h]

def reflection (i : Dir α) : Moves α :=
  ⟨Γ.reflect i,Γ.reflect i,Γ.reflect_twice i,Γ.reflect_twice i⟩

theorem reflections_commute {i j : Dir α} (h : Γ.adj i.1 j.1) :
    Commute (Γ.reflection i) (Γ.reflection j) := by
  have hn : i ≠ j := by rintro rfl; exact Γ.loopless _ h
  apply Units.ext
  apply LinearMap.ext
  intro x
  funext a
  change Γ.reflect i (Γ.reflect j x) a = Γ.reflect j (Γ.reflect i x) a
  by_cases hi : a = i
  · subst a
    rw [Γ.reflect_other hn (Γ.reflect i x), Γ.reflect_same, Γ.reflect_same,
      Γ.total_unchanged (fun hc => hc.2 h), Γ.reflect_other hn]
  by_cases hj : a = j
  · subst a
    rw [Γ.reflect_other hi (Γ.reflect j x), Γ.reflect_same, Γ.reflect_same,
      Γ.total_unchanged (fun hc => hc.2 (Γ.sym h)), Γ.reflect_other hi]
  rw [Γ.reflect_other hi, Γ.reflect_other hj, Γ.reflect_other hj, Γ.reflect_other hi]

def step (i : Dir α) := Γ.reflection i * Γ.reflection (flip i)

theorem step_apply (i : Dir α) (x : Space α) :
    (Γ.step i).val x = Γ.reflect i (Γ.reflect (flip i) x) := rfl

theorem step_flip (i : Dir α) : Γ.step i * Γ.step (flip i) = 1 := by
  rw [step, step, flip_flip]
  have hi (j : Dir α) : Γ.reflection j * Γ.reflection j = 1 := Units.ext (Γ.reflect_twice j)
  rw [mul_assoc, ← mul_assoc (Γ.reflection (flip i)), hi, one_mul, hi]

theorem steps_commute {i j : Dir α} (h : Γ.adj i.1 j.1) :
    Commute (Γ.step i) (Γ.step j) :=
  ((Γ.reflections_commute h).mul_right
    (Γ.reflections_commute (i := i) (j := flip j) h)).mul_left
      ((Γ.reflections_commute (i := flip i) (j := j) h).mul_right
        (Γ.reflections_commute (i := flip i) (j := flip j) h))

end Graph

variable {α V : Type u} [Finite α] (C : Complex α V)

def Complex.matrix : Weight α V (Moves α) := fun _ i _ => C.graph.step i

theorem Complex.matrix_flat : Flat C C.matrix :=
  ⟨fun {_ d _} _ => C.graph.step_flip d, fun _ _ h _ _ => (C.graph.steps_commute h).eq⟩

end Parafree.Special
