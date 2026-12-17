module

public import Parafree.HmlChart
import Lean.Elab.Tactic.Omega

/-!
# Extension of both affine representations to compatible coordinates
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Lamp

open Family

namespace Chart

variable {k G : Type} [Field k] [Group G] (C : Chart k G)

def height (x : Completion G) : ℤ := C.ht ((approx x 1).choose)

def series (x : Completion G) : Seq k :=
  fun i => C.tr ((approx x (i+1)).choose) i

theorem height_eq {x : Completion G} {y : G} {n : ℕ}
    (h : proj G (n+1) x = quot G (n+1) y) : C.height x = C.ht y :=
  (C.congr (((approx x 1).choose_spec 1 le_rfl).symm.trans
    ((down_proj (show 1 ≤ n+1 by omega) x).symm.trans
      (congrArg (down G (show 1 ≤ n+1 by omega)) h)))).1

theorem series_eq {x : Completion G} {y : G} {n : ℕ}
    (h : proj G (n+1) x = quot G (n+1) y) (i : ℕ) (hi : i ≤ n) :
    C.series x i = C.tr y i :=
  (C.congr (((approx x (i+1)).choose_spec (i+1) le_rfl).symm.trans
    ((down_proj (Nat.succ_le_succ hi) x).symm.trans
      (congrArg (down G (Nat.succ_le_succ hi)) h)))).2 i le_rfl

def extend : Chart k (Completion G) where
  ht := C.height
  tr := C.series
  degree x y := by
    obtain ⟨a,ha⟩ := approx x 1
    obtain ⟨b,hb⟩ := approx y 1
    have hab : proj G 1 (x*y) = quot G 1 (a*b) := by
      rw [map_mul,map_mul,ha _ le_rfl,hb _ le_rfl]
    rw [C.height_eq hab,C.degree,C.height_eq (ha _ le_rfl),C.height_eq (hb _ le_rfl)]
  product x y := by
    ext i
    obtain ⟨a,ha⟩ := approx x (i+1)
    obtain ⟨b,hb⟩ := approx y (i+1)
    have hab : proj G (i+1) (x*y) = quot G (i+1) (a*b) := by
      rw [map_mul,map_mul,ha _ le_rfl,hb _ le_rfl]
    rw [C.series_eq hab _ le_rfl,C.product,Pi.add_apply,Pi.add_apply,
      C.series_eq (ha _ le_rfl) _ le_rfl,C.height_eq (ha _ le_rfl),
      turn_equal (C.series_eq (hb _ le_rfl))]

theorem ht_unit (x : G) : C.extend.ht (unit G x) = C.ht x := C.height_eq (proj_unit x 1)
theorem tr_unit (x : G) : C.extend.tr (unit G x) = C.tr x :=
  funext fun i => C.series_eq (proj_unit x (i+1)) i le_rfl

end Chart

variable (k : Type) [Field k]

abbrev W := Multiplicative (Seq k) ⋊[action k] Multiplicative ℤ

def images (z : ℤ) : Bool → W k
  | false => ⟨Multiplicative.ofAdd (marker k),1⟩
  | true => ⟨1,Multiplicative.ofAdd z⟩

def raw (z : ℤ) : Chart k Two where
  ht x := (FreeGroup.lift (images k z) x).right.toAdd
  tr x := (FreeGroup.lift (images k z) x).left.toAdd
  degree x y := by rw [map_mul]; rfl
  product x y := by rw [map_mul,SemidirectProduct.mul_left]; rfl

def plus : Chart k (P Bool) := (raw k 1).extend
def minus : Chart k (P Bool) := (raw k (-1)).extend

theorem raw_height (x : Two) : (raw k (-1)).ht x = -(raw k 1).ht x := by
  induction x using FreeGroup.induction_on with
  | C1 => rw [Chart.ht_one,Chart.ht_one,neg_zero]
  | of b =>
    simp only [raw,FreeGroup.lift_apply_of]
    cases b <;> rfl
  | inv_of b ih => rw [Chart.ht_inv,Chart.ht_inv,ih]
  | mul x y hx hy => rw [Chart.degree,Chart.degree,hx,hy,neg_add]

theorem opposite (x : P Bool) : (minus k).ht x = -(plus k).ht x :=
  raw_height k ((approx x 1).choose)

theorem ht_false : (plus k).ht (letter false) = 0 := by
  rw [plus,letter,Chart.ht_unit]
  simp only [raw,letters,FreeGroup.lift_apply_of]
  rfl

theorem ht_true : (plus k).ht (letter true) = 1 := by
  rw [plus,letter,Chart.ht_unit]
  simp only [raw,letters,FreeGroup.lift_apply_of]
  rfl

theorem tr_false (z : ℤ) : (raw k z).extend.tr (letter false) = marker k := by
  rw [letter,Chart.tr_unit]
  simp only [raw,letters,FreeGroup.lift_apply_of]
  rfl

theorem tr_true (z : ℤ) : (raw k z).extend.tr (letter true) = 0 := by
  rw [letter,Chart.tr_unit]
  simp only [raw,letters,FreeGroup.lift_apply_of]
  rfl

theorem ht_pair (s : Bits) (i : Bool) : (plus k).ht (pair s i) = 0 :=
  ((raw k 1).height_eq ((pair_initial s i).trans (map_one _).symm)).trans
    (Chart.ht_one _)

end Parafree.Pro.Homology.Lamp
