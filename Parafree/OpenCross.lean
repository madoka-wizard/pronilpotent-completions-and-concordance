module

public import Parafree.CrossRows
public import Parafree.RegularPair
public import Parafree.FiniteDetection
import Lean.Elab.Tactic.Omega

/-!
# A crossed homomorphism on the chosen open subgroup
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {Q : Type u} [Group Q] {p : ℕ}




open Submodule Finsupp

theorem no_row {x y : G} (hp : p.Prime) (h : Lifts G p)
    (h₁ : Distinguishes p x y) (h₂ : Distinguishes p y x)
    (q : G →* Q) (hr : ResiduallyP Q p) (a : GroupRing Q p) (ha : a ≠ 0) :
    a • single y 1 ∉ span (GroupRing Q p) (rows ((regular Q p).comp q) x) := by
  intro ht
  obtain ⟨b,hb⟩ := evaluate_row.{u,u,u} ht
  obtain ⟨P,hP,hf,hP',f,hf'⟩ := detect_group_ring hr ha
  let _ := Fintype.ofFinite P
  apply hf'
  refine (no_pair_relation hp hP' h h₁ h₂ (f.comp q) (a := push p f b) ?_).2
  intro d hd
  refine hb (push p f) d ?_
  intro g k
  change d (g*k) = _ + push p f (regular Q p (q g)) * _
  rw [push_reg]
  exact hd _ _

namespace Model

variable (M : Model Q p) (U : Subgroup Q)

theorem open_cross (hp : p.Prime) (hi : Indicable Q) (hv : VirtAb Q)
    (hr : ResiduallyP U p) {x y : G} (h : Lifts G p)
    (h₁ : Distinguishes p x y) (h₂ : Distinguishes p y x) (q : G →* U) :
    ∃ d : G → M.D, Cross (M.act.comp (U.subtype.comp q)) d ∧
      d x = 0 ∧ d y ≠ 0 ∧ ∀ g, d g ∈ hull M.act U := by
  let S := hull M.act U
  let f : GroupRing U p →+* S :=
    (M.on U).codRestrict S.toSubring (M.on_mem_hull U hp)
  have hf : Function.Injective f := fun _ _ he => M.on_inj U (congrArg Subtype.val he)
  have hL : ∀ a, Left f.range a := by
    intro a
    have ho := leftOre_range _ (M.on_inj U)
      (group_left_ore hp (hi.subgroup U) (hv.subgroup U))
    obtain ⟨_,⟨b,rfl⟩,hb,c,hc⟩ := ho.clear (M.hull_le U a.property)
    exact ⟨f b,⟨b,rfl⟩,fun h => hb (congrArg Subtype.val h),c,Subtype.ext hc⟩
  obtain ⟨d,hd,hx,hy⟩ := exists_cross_of_fraction hf hL (no_row hp h h₁ h₂ q hr)
  refine ⟨fun g => (d g).val,?_,congrArg Subtype.val hx,fun e => hy (Subtype.ext e),
    fun g => (d g).property⟩
  intro g k
  have hh : (d (g*k)).val = (d g).val + M.on U (regular U p (q g)) * (d k).val :=
    congrArg Subtype.val (hd g k)
  rw [M.on_reg] at hh
  exact hh

end Model

end Parafree.Fractions
