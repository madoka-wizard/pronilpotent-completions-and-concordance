module

public import Parafree.HmlDistinct
public import Parafree.HmlRational
import Lean.Elab.Tactic.Omega

/-!
# Separating the marker line by rational-function-valued coordinates
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Lamp

open Family

variable (k : Type) [Field k]

abbrev line := Submodule.span (RatK k) ({entry k (marker k)} : Set (Space k))

def exceptional (s t : Bits) : Prop :=
  entry k (code k s) - entry k (code k t) ∈ line k

theorem exceptional_countable [Countable k] (t : Bits) :
    Set.Countable {s | exceptional k s t} := by
  let _ := rat_countable k
  let h : Bits → Space k := fun s => entry k (code k s) - entry k (code k t)
  have hinj : Function.Injective h :=
    sub_left_injective.comp ((entry_injective k).comp (code_injective k))
  let v : RatK k → Space k := fun a => a • entry k (marker k)
  apply ((Set.countable_range v).preimage hinj).mono
  exact fun _ h => Submodule.mem_span_singleton.mp h

theorem marker_ne : entry k (marker k) ≠ 0 := by
  intro he
  have ha := entry_injective k (he.trans (map_zero _).symm)
  exact one_ne_zero (show (1 : k) = 0 from congrFun ha 0)

abbrev Functional := Space k →ₗ[RatK k] RatK k

theorem separate_marker : ∃ f : Functional k, f (entry k (marker k)) ≠ 0 := by
  obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem
    (show entry k (marker k) ∉ (⊥ : Submodule (RatK k) (Space k)) from
      fun h => marker_ne k (Submodule.mem_bot _ |>.mp h))
  exact ⟨f,hf⟩

theorem separate_code {s t : Bits} (h : ¬ exceptional k s t) :
    ∃ f : Functional k, f (entry k (marker k)) = 0 ∧
      f (entry k (code k s)) ≠ f (entry k (code k t)) := by
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem
    (show entry k (code k s) - entry k (code k t) ∉ line k from h)
  rw [map_sub,sub_ne_zero] at hf
  exact ⟨f,hker (Submodule.mem_span_singleton_self _),hf⟩

theorem entry_turn (x : Seq k) (n : ℤ) :
    entry k (((shift k)^n) x) = (speed k)^n • entry k x := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero,zpow_zero,one_smul]; rfl
  | succ n ih =>
    rw [add_comm,zpow_add,zpow_one,LinearEquiv.mul_apply,entry_shift,ih,
      zpow_add₀ (speed_ne k),zpow_one,mul_smul]
  | pred n ih =>
    have hh (u : Seq k) : entry k ((shift k)⁻¹ u) = (speed k)⁻¹ • entry k u := by
      have h := entry_shift k ((shift k)⁻¹ u)
      rw [shift_apply,shift_inv] at h
      rw [← inv_smul_smul₀ (speed_ne k) (entry k _),← h]
    rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg,zpow_one,LinearEquiv.mul_apply,hh,ih,
      zpow_add₀ (speed_ne k),zpow_neg (speed k) 1,zpow_one,mul_smul]

variable {k}

def value {G : Type} [Group G] (f : Functional k) (C : Chart k G) (x : G) : RatK k :=
  f (entry k (C.tr x))

theorem value_mul {G : Type} [Group G] (f : Functional k) (C : Chart k G) (x y : G) :
    value f C (x*y) = value f C x + (speed k)^(C.ht x) * value f C y := by
  simp only [value,C.product,map_add,entry_turn,map_smul,smul_eq_mul]

end Parafree.Pro.Homology.Lamp
