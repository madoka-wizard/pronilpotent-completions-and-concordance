module

public import Parafree.HmlTilesAction
public import Mathlib.Data.Fintype.Sigma
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Counting orbits under a finite index subgroup acting freely
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Tiles

open Adic Adic.Delta CategoryTheory MulAction
open scoped Classical

variable {B X I : Type} [Group B] [MulAction B X] (L : Subgroup B)
  [MulAction L X] (s : Reps B X I)

def label (z : O L X) := s.code z.out
abbrev Over (i : I) := {z : O L X // label L s z = i}
def choice {i : I} (z : Over L s i) := s.move z.val.out

theorem choice_spec {i : I} (z : Over L s i) :
    choice L s z • s.point i = z.val.out := by
  have he := s.hit z.val.out
  rw [show s.code z.val.out = i from z.property] at he
  exact he

def orbitLift (i : I) (z : Over L s i × s.U i) : B ⧸ L :=
  QuotientGroup.mk (choice L s z.1 * z.2.val)⁻¹

theorem eval_orbit {i : I} (z : Over L s i) (a : s.U i) :
    (choice L s z * a.val) • s.point i = z.val.out := by
  rw [mul_smul,mem_stabilizer_iff.mp a.property,choice_spec]

variable (inheritance : ∀ (k : L) (x : X), k • x = k.val • x)

include inheritance in
theorem lift_inj (hf : Free L X) (i : I) : Function.Injective (orbitLift L s i) := by
  rintro ⟨z,a⟩ ⟨w,b⟩ h
  let c := choice L s z * a.val
  let d := choice L s w * b.val
  have hm : c * d⁻¹ ∈ L := by
    have hh : c⁻¹⁻¹ * d⁻¹ ∈ L := QuotientGroup.eq.mp h
    rwa [inv_inv] at hh
  let k : L := ⟨_,hm⟩
  have he : k • w.val.out = z.val.out := by
    rw [inheritance]
    change (c * d⁻¹) • w.val.out = _
    rw [← eval_orbit L s w b,mul_smul]
    exact (congrArg (fun x => c • x) (inv_smul_smul d (s.point i))).trans
      (eval_orbit _ _ _ _)
  have he' : z = w := by
    apply Subtype.ext
    have hs : (orbitRel L X) z.val.out w.val.out := ⟨k,he⟩
    exact (Quotient.out_eq z.val).symm.trans ((Quotient.sound hs).trans (Quotient.out_eq w.val))
  subst w
  have hh : c * d⁻¹ = 1 := congrArg Subtype.val (hf k _ he)
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel (mul_inv_eq_one.mp hh)))

include inheritance in
theorem lift_surj (i : I) : Function.Surjective (orbitLift L s i) := by
  intro b
  induction b using QuotientGroup.induction_on with
  | H b =>
    let x := b⁻¹ • s.point i
    let z : O L X := Quotient.mk _ x
    have hr : (orbitRel L X) z.out x := Quotient.exact (Quotient.out_eq z)
    obtain ⟨k,hk⟩ := hr
    change k • x = z.out at hk
    rw [inheritance] at hk
    have h : label L s z = i := by
      rw [label,← hk,s.code_smul]
      exact s.at_point _ _
    let w : Over L s i := ⟨z,h⟩
    let a := (choice L s w)⁻¹ * (k.val * b⁻¹)
    have ha : a ∈ s.U i := by
      rw [Reps.U,mem_stabilizer_iff]
      unfold a
      rw [mul_smul,inv_smul_eq_iff,mul_smul,choice_spec]
      exact hk
    refine ⟨(w,⟨a,ha⟩),?_⟩
    apply QuotientGroup.eq.mpr
    change (choice L s w * a)⁻¹⁻¹ * b ∈ L
    rw [inv_inv,show choice L s w * a = k.val * b⁻¹ from mul_inv_cancel_left _ _,
      inv_mul_cancel_right]
    exact k.property

include inheritance in
theorem over_card (hf : Free L X) (i : I) :
    Nat.card (Over L s i) * Nat.card (s.U i) = L.index := by
  rw [L.index_eq_card,← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective (orbitLift L s i)
    ⟨lift_inj L s inheritance hf i,lift_surj L s inheritance i⟩)

end Parafree.Pro.Homology.Revised.Tiles

end

/-!
## The orbit formula and sums and products of representative systems
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Tiles

open Adic Adic.Delta CategoryTheory MulAction
open scoped Classical

variable {B X I : Type} [Group B] [MulAction B X] (L : Subgroup B)
  [MulAction L X] (s : Reps B X I)

theorem count_orbits [Fintype I] (hr : ∀ (k : L) (x : X), k • x = k.val • x)
    (hf : Free L X) (hi : L.index ≠ 0) :
    Nat.card (O L X) = ∑ i, L.index / Nat.card (s.U i) := by
  have he (i : I) := over_card L s hr hf i
  have ha (i : I) : Nat.card (Over L s i) ≠ 0 := by
    intro hz
    exact hi ((he i).symm.trans (by rw [hz,zero_mul]))
  have hb (i : I) : Nat.card (s.U i) ≠ 0 := by
    intro hz
    exact hi ((he i).symm.trans (by rw [hz,mul_zero]))
  let _ : ∀ i, Finite (Over L s i) := fun i => Nat.finite_of_card_ne_zero (ha i)
  have hc : Nat.card (O L X) = Nat.card (Σ i, Over L s i) :=
    Nat.card_congr (Equiv.sigmaFiberEquiv (label L s)).symm
  rw [hc,Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [← he i,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (hb i))]

variable {Y J : Type} [MulAction B Y] (t : Reps B Y J)

def disjoint : Reps B (X ⊕ Y) (I ⊕ J) where
  point := Sum.map s.point t.point
  code := Sum.map s.code t.code
  move := Sum.elim s.move t.move
  hit p := by
    cases p with
    | inl x => exact congrArg Sum.inl (s.hit x)
    | inr y => exact congrArg Sum.inr (t.hit y)
  at_point g p := by
    cases p with
    | inl i => exact congrArg Sum.inl (s.at_point g i)
    | inr j => exact congrArg Sum.inr (t.at_point g j)

include s in
theorem code_equiv : Nonempty (O B X ≃ I) := by
  let f : O B X → I := Quotient.lift s.code (by
    intro x y he
    obtain ⟨g,rfl⟩ := (show ∃ g : B, g • y = x from he)
    exact s.code_smul _ _)
  let r (i : I) : O B X := Quotient.mk _ (s.point i)
  refine ⟨⟨f,r,?_,?_⟩⟩
  · intro z
    induction z using Quotient.inductionOn with
    | _ x =>
      exact (Quotient.sound (show (orbitRel B X) x (s.point (s.code x)) from
        ⟨s.move x,s.hit x⟩)).symm
  intro i
  change s.code (s.point i) = i
  simpa using s.at_point 1 i

theorem orbits_sum (B X Y : Type) [Group B] [MulAction B X] [MulAction B Y]
    [Finite (O B X)] [Finite (O B Y)] :
    Nat.card (O B (X ⊕ Y)) = Nat.card (O B X) + Nat.card (O B Y) := by
  obtain ⟨a⟩ := Reps.exists_reps B X
  obtain ⟨b⟩ := Reps.exists_reps B Y
  obtain ⟨e⟩ := code_equiv (disjoint a b)
  rw [Nat.card_congr e,Nat.card_sum]

end Parafree.Pro.Homology.Revised.Tiles

end

/-!
## Orbit counts on a product with coordinate actions
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Tiles

open Adic Adic.Delta MulAction
open scoped Classical

variable {B C X Y I J : Type} [Group B] [Group C] [MulAction B X] [MulAction C Y]
  (s : Reps B X I) (t : Reps C Y J)

@[instance_reducible] def coordinate (B C X Y : Type) [Group B] [Group C] [MulAction B X] [MulAction C Y] :
    MulAction (B × C) (X × Y) where
  smul g z := (g.1 • z.1,g.2 • z.2)
  one_smul _ := Prod.ext (one_smul _ _) (one_smul _ _)
  mul_smul a b _ := Prod.ext (mul_smul a.1 b.1 _) (mul_smul a.2 b.2 _)

section
local instance : MulAction (B × C) (X × Y) := coordinate B C X Y

def pair : Reps (B × C) (X × Y) (I × J) where
  point := Prod.map s.point t.point
  code := Prod.map s.code t.code
  move := Prod.map s.move t.move
  hit p := Prod.ext (s.hit p.1) (t.hit p.2)
  at_point g p := Prod.ext (s.at_point g.1 p.1) (t.at_point g.2 p.2)

def stabilizerEquiv (i : I) (j : J) : (pair s t).U (i,j) ≃ (s.U i × t.U j) where
  toFun x := (⟨x.val.1,mem_stabilizer_iff.mpr (congrArg Prod.fst
    (mem_stabilizer_iff.mp x.property))⟩,⟨x.val.2,mem_stabilizer_iff.mpr (congrArg Prod.snd
    (mem_stabilizer_iff.mp x.property))⟩)
  invFun x := ⟨(x.1.val,x.2.val),mem_stabilizer_iff.mpr
    (Prod.ext (mem_stabilizer_iff.mp x.1.property) (mem_stabilizer_iff.mp x.2.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl

attribute [local instance 2100] Prod.mulAction

theorem pair_count [Fintype I] [Fintype J] (L : Subgroup (B × C))
    [MulAction L X] [MulAction L Y]
    (hX : ∀ (k : L) (x : X), k • x = k.val.1 • x)
    (hY : ∀ (k : L) (y : Y), k • y = k.val.2 • y)
    (hf : Free L (X × Y)) (hn : L.index ≠ 0) :
    Nat.card (O L (X × Y)) = ∑ p : I × J,
      L.index / (Nat.card (s.U p.1) * Nat.card (t.U p.2)) := by
  rw [@count_orbits (B × C) (X × Y) (I × J) _ (coordinate B C X Y) L Prod.mulAction (pair s t) _ (fun k z => Prod.ext (hX k z.1) (hY k z.2)) hf hn]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  rw [Nat.card_congr (stabilizerEquiv s t i j),Nat.card_prod]

end

end Parafree.Pro.Homology.Revised.Tiles

end
