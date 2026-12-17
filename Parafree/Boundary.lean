module

public import Parafree.Alignments
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega

/-!
# Finite boundaries as differences over the two-element field
-/

@[expose] public section

namespace Parafree.Cuts

universe u

variable {G : Type u} [Group G] {A B : Set G}

def boundary (A : Set G) (s : G) : Set G := {x | ¬ (x ∈ A ↔ x * s ∈ A)}

def Almost (A : Set G) : Prop := ∀ s, (boundary A s).Finite

noncomputable def cost (A : Set G) (s : G) := (boundary A s).ncard

theorem mem_boundary {x s : G} : x ∈ boundary A s ↔ ¬ (x ∈ A ↔ x*s ∈ A) := Iff.rfl

theorem Almost.compl (ha : Almost A) : Almost Aᶜ := by
  intro s
  exact (ha s).subset fun x hx => by
    simp only [mem_boundary, Set.mem_compl_iff] at hx ⊢
    tauto

theorem Almost.inter (ha : Almost A) (hb : Almost B) : Almost (A ∩ B) := by
  intro s
  apply ((ha s).union (hb s)).subset
  intro x hx
  simp only [Set.mem_union, mem_boundary, Set.mem_inter_iff] at hx ⊢
  tauto

theorem cost_compl (A : Set G) (g : G) : cost Aᶜ g = cost A g := by
  have he : boundary Aᶜ g = boundary A g := by ext; simp [mem_boundary]; tauto
  rw [cost,he,cost]

noncomputable def flag (A : Set G) (x : G) : ZMod 2 := by
  classical
  exact if x ∈ A then 1 else 0

theorem flag_sub (A : Set G) (g x : G) :
    flag A (x*g) - flag A x ≠ 0 ↔ x ∈ boundary A g := by
  classical
  by_cases hx : x ∈ A <;> by_cases hy : x*g ∈ A <;> simp [flag,hx,hy,mem_boundary]

noncomputable def diff (ha : Almost A) (g : G) : G →₀ ZMod 2 :=
  Finsupp.ofSupportFinite (fun x => flag A (x*g) - flag A x)
    ((ha g).subset fun _ hx => (flag_sub _ _ _).mp hx)

theorem diff_apply (ha : Almost A) (g x : G) :
    diff ha g x = flag A (x*g) - flag A x := rfl

theorem diff_support (ha : Almost A) (g : G) :
    (↑(diff ha g).support : Set G) = boundary A g := by
  ext x
  rw [Finset.mem_coe,Finsupp.mem_support_iff,diff_apply,flag_sub]

theorem diff_card (ha : Almost A) (g : G) : (diff ha g).support.card = cost A g := by
  rw [cost,← diff_support ha, Set.ncard_coe_finset]

theorem diff_one (ha : Almost A) : diff ha 1 = 0 := by
  ext x
  simp [diff_apply]

theorem diff_mul (ha : Almost A) (g h : G) :
    diff ha (g*h) = diff ha g + (diff ha h).mapDomain (· * g⁻¹) := by
  ext x
  have e : (diff ha h).mapDomain (· * g⁻¹) x = diff ha h (x*g) := by
    simpa using Finsupp.mapDomain_apply
      (show Function.Injective (fun y : G => y*g⁻¹) from fun _ _ he => mul_right_cancel he)
      (diff ha h) (x*g)
  rw [Finsupp.add_apply,e,diff_apply,diff_apply,diff_apply,mul_assoc,add_comm,sub_add_sub_cancel]

theorem diff_inv (ha : Almost A) (g : G) :
    diff ha g⁻¹ = 0 - (diff ha g).mapDomain (· * g) := by
  have he := diff_mul ha g⁻¹ g
  rw [inv_mul_cancel,diff_one,inv_inv] at he
  exact eq_sub_iff_add_eq.mpr he.symm

theorem diff_sum (ha : Almost A) (g : G) :
    diff ha g = ∑ i : (diff ha g).support, Finsupp.single (i.val : G) (1 : ZMod 2) := by
  classical
  have e (i : G) (hi : i ∈ (diff ha g).support) : diff ha g i = 1 := by
    have hex : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact hex _ (Finsupp.mem_support_iff.mp hi)
  calc
    diff ha g = ∑ i ∈ (diff ha g).support, Finsupp.single i (diff ha g i) :=
      (Finsupp.sum_single _).symm
    _ = ∑ i ∈ (diff ha g).support, Finsupp.single i (1 : ZMod 2) :=
      Finset.sum_congr rfl fun i hi => by rw [e i hi]
    _ = _ := (Finset.sum_attach _ _).symm

end Parafree.Cuts
