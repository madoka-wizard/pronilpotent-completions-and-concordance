module

public import Parafree.HmlSubstitution
import Lean.Elab.Tactic.Omega

/-!
# A substitution which preserves detection at every commutator depth
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Revised.Branches

open Family Lamp Surface
open scoped commutatorElement

variable {k α : Type} [Field k]

theorem completion_ext {G H : Type} [Group G] [Group H] [Group.FG G]
    {f g : Completion G →* Completion H} (he : f.comp (unit G) = g.comp (unit G)) : f = g := by
  apply MonoidHom.ext
  intro x
  apply coord_ext
  intro n
  have hf (p : Completion G →* Completion H) : FiniteLevel ((proj H n).comp p) :=
    ⟨n,by rw [fg_proj_ker]; exact lowerCentral_le_ker _ (nil_stage _ _)⟩
  exact DFunLike.congr_fun ((hf f).ext (hf g) (fun a =>
    congrArg (proj H n) (DFunLike.congr_fun he a))) x

abbrev a := letter false
abbrev b := letter true

theorem end_ext {f g : P Bool →* P Bool} (ha : f a = g a) (hb : f b = g b) : f = g := by
  apply completion_ext
  apply FreeGroup.ext_hom
  rintro (_|_)
  · exact ha
  · exact hb

def step : P Bool →* P Bool := (two_substitute ⁅b,a⁆ b).choose

theorem step_a : step a = ⁅b,a⁆ := (two_substitute ⁅b,a⁆ b).choose_spec.1
theorem step_b : step b = b := (two_substitute ⁅b,a⁆ b).choose_spec.2

def push : ℕ → P Bool →* P Bool
  | 0 => MonoidHom.id _
  | n+1 => step.comp (push n)

theorem push_b (n : ℕ) : push n b = b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [push,MonoidHom.comp_apply,ih,step_b]

theorem next_iter (n : ℕ) : iterBracket ⁅b,a⁆ b n = iterBracket a b (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterBracket,ih]; rfl

theorem push_a (n : ℕ) : push n a = iterBracket a b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [push,MonoidHom.comp_apply,ih,iter_map,step_a,step_b,next_iter]

theorem raw_a (k : Type) [Field k] (z : ℤ) : (raw k z).extend.ht a = 0 := by
  rw [a,letter,Chart.ht_unit]
  simp only [raw,letters,FreeGroup.lift_apply_of]
  rfl

theorem raw_b (k : Type) [Field k] (z : ℤ) : (raw k z).extend.ht b = z := by
  rw [b,letter,Chart.ht_unit]
  simp only [raw,letters,FreeGroup.lift_apply_of]
  rfl

theorem ht_step (k : Type) [Field k] (z : ℤ) (i : Bool) :
    (raw k z).extend.ht (step (letter i)) = (raw k z).extend.ht (letter i) := by
  cases i
  · change (raw k z).extend.ht (step a) = (raw k z).extend.ht a
    rw [step_a,Chart.ht_comm,raw_a]
  · rw [show step (letter true) = letter true from step_b]

theorem tr_step (k : Type) [Field k] (z : ℤ) (i : Bool) :
    (raw k z).extend.tr (step (letter i)) =
      (shift k ^ z) ((raw k z).extend.tr (letter i)) - (raw k z).extend.tr (letter i) := by
  cases i
  · change (raw k z).extend.tr (step a) = _
    rw [step_a,Chart.tr_comm_right _ _ _ (raw_a k z),raw_b]
  · rw [show step (letter true) = letter true from step_b,tr_true,map_zero,sub_zero]

theorem ht_push (k : Type) [Field k] (z : ℤ) (n : ℕ) (x : P Bool) :
    (raw k z).extend.ht (push n x) = (raw k z).extend.ht x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [push,MonoidHom.comp_apply,height_fixed _ _ (ht_step k z),ih]

theorem value_push (f : Functional k) (z : ℤ) (n : ℕ) (x : P Bool) :
    value f (raw k z).extend (push n x) =
      (speed k ^ z - 1)^n * value f (raw k z).extend x := by
  induction n with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ n ih =>
    unfold value at ih ⊢
    rw [push,MonoidHom.comp_apply,series_transform _ _ _ (ht_step k z) (tr_step k z),
      map_sub,entry_turn,map_sub,map_smul,smul_eq_mul,ih]
    ring

theorem speed_ne_one (k : Type) [Field k] : speed k ≠ 1 := by
  open Polynomial in
    intro he
    have hu : (1+X : k[X]) = 1 :=
      IsFractionRing.injective k[X] (RatK k) (he.trans (map_one _).symm)
    exact X_ne_zero (add_left_cancel (hu.trans (add_zero _).symm))

end Parafree.Pro.Homology.Revised.Branches
