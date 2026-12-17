module

public import Parafree.HmlDilation
import Lean.Elab.Tactic.Omega

/-!
# One integral surface class detected after every iterated substitution
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Revised.Branches

open Family Lamp Surface
open scoped commutatorElement

variable {k α : Type} [Field k]

def scale (k : Type) [Field k] (n : ℕ) : RatK k :=
  (speed k ^ (1 : ℤ) - 1)^n * (speed k ^ (-1 : ℤ) - 1)^n

theorem scale_ne (k : Type) [Field k] (n : ℕ) : scale k n ≠ 0 := by
  rw [scale,zpow_neg,zpow_one]
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (speed_ne_one k)))
    (pow_ne_zero _ (sub_ne_zero.mpr (fun h => speed_ne_one k (inv_eq_one.mp h))))

theorem cup_scale (f g : Functional k) (n : ℕ) (x y : P Bool) :
    cup f g (push n x) (push n y) = scale k n * cup f g x y := by
  rw [cup,cup,scale,plus,minus,value_push,value_push,ht_push]
  ring

theorem eval_scale (f g : Functional k) (n : ℕ) (x u y v : P Bool) :
    eval (cup f g) (push n x) (push n u) (push n y) (push n v) =
    scale k n * eval (cup f g) x u y v := by
  simp only [eval,← map_mul,← map_commutatorElement,cup_scale,mul_sub,mul_add]

theorem eval_trivial (f g : Functional k) (x y : P Bool) :
    eval (cup f g) 1 x b y = 0 := by
  have ha (l : Functional k) (z : ℤ) : value l (raw k z).extend 1 = 0 := by
    rw [value,Chart.tr_one,map_zero,map_zero]
  have hb (l : Functional k) (z : ℤ) : value l (raw k z).extend b = 0 := by
    rw [value,b,tr_true,map_zero,map_zero]
  simp [eval,cup,plus,minus,ha,hb,commutatorElement_def]

theorem detected (k : Type) [Field k] [Countable k] :
    ∃ (s : Bits) (f g : Functional k), eval (cup f g) a (pair s false) b (pair s true) ≠ 0 := by
  let t : Bits := fun _ => false
  obtain ⟨s,h⟩ : ∃ s, ¬ exceptional k s t := by
    by_contra! h
    exact cant_count ((exceptional_countable k t).mono (fun x _ => h x))
  obtain ⟨f,hf,hst⟩ := separate_code k h
  obtain ⟨g,hg⟩ := separate_marker k
  have hn : ∃ s, f (Lamp.entry k (Lamp.code k s)) ≠ 0 := by
    by_contra! hx
    exact hst ((hx s).trans (hx t).symm)
  obtain ⟨s,hs⟩ := hn
  refine ⟨s,f,g,?_⟩
  rw [a,b,on_handle f g hf]
  exact neg_ne_zero.mpr (mul_ne_zero hs hg)

theorem discriminate {D : Type} [Group D] {s : Bits} {f g : Functional k}
    (h : eval (cup f g) a (pair s false) b (pair s true) ≠ 0)
    (j l : P Bool →* D) (r : D →* P Bool) (n : ℕ)
    (hj : r (j a) = iterBracket a b n) (hl : r (l a) = 1)
    (hb : r (j b) = b) (hb' : r (l b) = b) :
    classes j ℤ s ≠ classes l ℤ s := by
  let c : D → D → RatK k := fun x y => cup f g (r x) (r y)
  have hc : Surface.Closed c := by
    intro x y z
    simpa only [c,map_mul] using Lamp.closed f g (r x) (r y) (r z)
  have he : r.comp j = push n :=
    end_ext (hj.trans (push_a n).symm) (hb.trans (push_b n).symm)
  obtain ⟨v,hv⟩ := integral_descends ℤ hc
  intro hh
  have ht := congrArg v hh
  rw [classes,classes,hv,hv] at ht
  have hx (x u y z : D) : eval c x u y z = eval (cup f g) (r x) (r u) (r y) (r z) := by
    simp only [c,eval,map_mul,map_commutatorElement]
  have hu (x) : r (j x) = push n x := DFunLike.congr_fun he x
  rw [hx,hx,hu,hu,hu,hu,eval_scale,show r (l (letter false)) = 1 from hl,
    show r (l (letter true)) = b from hb',eval_trivial] at ht
  exact mul_ne_zero (scale_ne k n) h ht

end Parafree.Pro.Homology.Revised.Branches
