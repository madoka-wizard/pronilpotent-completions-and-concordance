module

public import Parafree.LinearOre
public import Parafree.AffineTree
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Field.ZMod
import Lean.Elab.Tactic.Omega

/-!
# Division rings for the finite stages of the tower
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G]


open nonZeroDivisors OreLocalization

variable {p : ℕ}

theorem group_left_ore (hp : p.Prime) (hi : Indicable G) (hv : VirtAb G)
    (a b : GroupRing G p) (hb : b ≠ 0) : ∃ x y : GroupRing G p, x ≠ 0 ∧ x*a = y*b := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := hi.uniqueProds
  let e := MonoidAlgebra.basis G (ZMod p)
  have hc : Graded (ZMod p) e := by
    intro x y k
    exact ⟨k,by simp [e,MonoidAlgebra.single_mul_single]⟩
  have hm (r : GroupRing G p) : r ∈ Submodule.span (ZMod p) (Set.range e) :=
    by rw [e.span_eq]; exact Submodule.mem_top
  obtain ⟨x,_,hx,y,_,he⟩ := common_left (ZMod p) e hv.smallGrowth hc
    e.linearIndependent (hm a) (hm b) hb
  exact ⟨x,y,hx,he⟩

@[instance_reducible] noncomputable def oreSetOfCommon (R : Type u) [Ring R] [NoZeroDivisors R] [Nontrivial R]
    (h : ∀ a b : R, b ≠ 0 → ∃ x y : R, x ≠ 0 ∧ x*a = y*b) :
    OreSet R⁰ := by
  choose x y hn he using fun (a : R) (b : R⁰) => h a b (nonZeroDivisors.coe_ne_zero b)
  refine ⟨?_,y,fun a b => ⟨x a b,mem_nonZeroDivisors_of_ne_zero (hn a b)⟩,he⟩
  intro a b s h
  have eq := mul_right_cancel₀ (nonZeroDivisors.coe_ne_zero s) h
  exact ⟨1,by rw [eq]⟩

structure Model (G : Type u) [Group G] (p : ℕ) where
  D : Type u
  [division : DivisionRing D]
  ρ : GroupRing G p →+* D
  faithful : Function.Injective ρ

attribute [instance] Model.division

theorem model_exists (hp : p.Prime) (hi : Indicable G) (hv : VirtAb G) :
    Nonempty (Model G p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := hi.uniqueProds
  let R := GroupRing G p
  let _ := oreSetOfCommon R (group_left_ore hp hi hv)
  exact ⟨⟨R[R⁰⁻¹],numeratorRingHom,
    numeratorHom_inj (S := R⁰) inf_le_left⟩⟩

noncomputable def Tower.model (T : Tower G) (hp : p.Prime) (i : ℕ) :
    Model (G ⧸ T.N i) p :=
  Classical.choice (model_exists hp (T.indicable i) (T.virtAb i))

end Parafree.Fractions
