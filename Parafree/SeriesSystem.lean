module

public import Parafree.SeriesIntegral
public import Parafree.TowerLimit
public import Mathlib.Algebra.Order.Group.PiLex
import Lean.Elab.Tactic.Omega

/-!
# A pair of opposite expansions at every rational layer
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

/-- Independence on subgroups containing a rational kernel suffices. -/
structure System (T : Tower G) (M : Model G p) : Prop where
  prime : p.Prime
  ind : ∀ {i} {H : Subgroup G}, T.N i ≤ H → Independent M.act H

theorem Tower.system (T : Tower G) (hp : p.Prime) (L : T.stages hp) :
    System T (T.limitModel hp L) := ⟨hp,fun h => T.independent hp L h⟩

abbrev Degree := Lex (ℕ → ℤ)

def sign (s : Bool) (x : Degree) : Degree := if s then -x else x

@[simp] theorem sign_zero (s : Bool) : sign s 0 = 0 := by cases s <;> simp [sign]

@[simp] theorem sign_eq_zero (s : Bool) (x : Degree) : sign s x = 0 ↔ x = 0 := by
  cases s <;> simp [sign]

theorem sign_add (s : Bool) (x y : Degree) : sign s (x+y) = sign s x + sign s y := by
  cases s <;> simp [sign,add_comm]


namespace System

variable (P : System T M) {i j m : ℕ} {x y : M.D}

def axis (i : ℕ) (s : Bool) : Axis M.act (T.N (i+1)) (T.N i) Degree where
  le := T.antitone (Nat.le_succ i)
  deg g := sign s (toLex (T.deg i g))
  prod a ha b hb := by rw [T.product _ _ (T.le _ ha) _ (T.le _ hb),toLex_add,sign_add]
  ker a ha := by
    rw [sign_eq_zero,← T.ker _ _ (T.le _ ha)]
    exact toLex.injective.eq_iff
  independent := P.ind le_rfl
  growth := T.virtAb _

theorem preserves (s : Bool) {g : G} (hg : g ∈ T.H i) :
    (P.axis i s).Preserves g := by
  intro t ht
  change sign s (toLex (T.deg i (g*t*g⁻¹))) = sign s (toLex (T.deg i t))
  rw [T.product _ _ ((T.H i).mul_mem hg (T.le _ ht)) _ ((T.H i).inv_mem hg),
    T.product _ _ hg _ (T.le _ ht),T.deg_inv hg,add_right_comm,add_neg_cancel,zero_add]

end System

end Parafree.Fractions
