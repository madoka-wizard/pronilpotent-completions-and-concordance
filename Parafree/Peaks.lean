module

public import Parafree.Reflections
import Lean.Elab.Tactic.Omega

/-!
# Detecting possible first letters of a shortest path

A coordinate is called a peak if it is strictly larger than all the
coordinates with which it clashes. Reflecting a positive vector at a
non-peak increases that coordinate and makes it a peak.
-/

@[expose] public section

namespace Parafree.Special.Graph

universe u

variable {α : Type u} (Γ : Graph α)

def Peak (x : Space α) (i : Dir α) : Prop :=
  ∀ j, Γ.clash i j → x j < x i

theorem no_peak_one (i : Dir α) : ¬ Γ.Peak 1 i :=
  fun h => (lt_irrefl (1 : ℤ)) (h _ (Γ.clash_flip i))

theorem peaks_adjacent {x : Space α} {i j : Dir α} (hi : Γ.Peak x i) (hj : Γ.Peak x j)
    (hne : i ≠ j) : Γ.adj i.1 j.1 := by
  by_contra hn
  have hc : Γ.clash i j := ⟨hne,hn⟩
  exact (hi _ hc).not_ge (hj _ (Γ.clash_sym hc)).le

variable [Finite α]

theorem le_total {x : Space α} (hp : ∀ i, 0 < x i)
    {i j : Dir α} (hc : Γ.clash i j) : x j ≤ Γ.total i x :=
  Finset.single_le_sum (f := x) (fun d _ => (hp d).le) (Γ.mem_neighbors.mpr hc)

theorem reflect_increases {x : Space α} {i : Dir α}
    (hp : ∀ j, 0 < x j) (hn : ¬ Γ.Peak x i) :
    (∀ j, x j ≤ Γ.reflect i x j) ∧ Γ.Peak (Γ.reflect i x) i := by
  obtain ⟨j,hj⟩ := not_forall.mp hn
  obtain ⟨hc,hle⟩ := Classical.not_imp.mp hj
  have ht := Γ.le_total hp hc
  have ht' := hp i
  have hr : Γ.total i x < Γ.reflect i x i := by
    rw [Γ.reflect_same]
    omega
  constructor
  · intro l
    by_cases h : l = i
    · subst l; omega
    · exact (Γ.reflect_other h x).symm.le
  · intro l hl
    rw [Γ.reflect_other (Ne.symm hl.1)]
    exact (Γ.le_total hp hl).trans_lt hr

theorem step_increases {x : Space α} {i : Dir α}
    (hp : ∀ j, 0 < x j) (hn : ¬ Γ.Peak x (flip i)) :
    let y := (Γ.step i).val x
    (∀ j, 0 < y j) ∧ Γ.Peak y i ∧
      ∀ j, Γ.Peak y j → j = i ∨ (Γ.adj i.1 j.1 ∧ Γ.Peak x j) := by
  rw [step_apply]
  obtain ⟨h₁,p₁⟩ := Γ.reflect_increases hp hn
  have pos₁ (j : Dir α) := (hp j).trans_le (h₁ j)
  have hn' : ¬ Γ.Peak (Γ.reflect (flip i) x) i := fun h =>
    (p₁ i (Γ.clash_sym (Γ.clash_flip i))).not_ge (h _ (Γ.clash_flip i)).le
  obtain ⟨h₂,p₂⟩ := Γ.reflect_increases pos₁ hn'
  refine ⟨fun j => (pos₁ j).trans_le (h₂ j), p₂, ?_⟩
  intro j hj
  by_cases he : j = i
  · exact Or.inl he
  have ha := Γ.peaks_adjacent p₂ hj (Ne.symm he)
  have hf : j ≠ flip i := by
    rintro rfl
    exact Γ.loopless _ ha
  refine Or.inr ⟨ha,fun l hl => ?_⟩
  have hlt := hj l hl
  rw [Γ.reflect_other he, Γ.reflect_other hf] at hlt
  exact ((h₁ l).trans (h₂ l)).trans_lt hlt

end Parafree.Special.Graph
