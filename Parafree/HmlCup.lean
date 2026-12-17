module

public import Parafree.HmlFunctional
public import Parafree.HmlSurface
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Evaluation of two crossed homomorphisms on the binary family
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Lamp

open Family Surface
open scoped commutatorElement

variable {k : Type} [Field k]

def cup (f g : Functional k) (x y : P Bool) : RatK k :=
  value f (plus k) x * ((speed k)^((minus k).ht x) * value g (minus k) y)

theorem closed (f g : Functional k) : Closed (cup f g) := by
  intro x y z
  have he : speed k ^ ((plus k).ht x) * speed k ^ ((minus k).ht x) = 1 := by
    rw [opposite,zpow_neg,mul_inv_cancel₀ (zpow_ne_zero _ (speed_ne k))]
  unfold cup
  rw [value_mul,value_mul,Chart.degree,zpow_add₀ (speed_ne k)]
  calc
    _ = (1 - speed k ^ ((plus k).ht x) * speed k ^ ((minus k).ht x)) *
        (value f (plus k) y * ((speed k)^((minus k).ht y) * value g (minus k) z)) := by ring
    _ = 0 := by rw [he,sub_self,zero_mul]

theorem on_handle (f g : Functional k) (hf : f (entry k (marker k)) = 0) (s : Bits) :
    eval (cup f g) (letter false) (pair s false) (letter true) (pair s true) =
      -(f (entry k (code k s)) * g (entry k (marker k))) := by
  have ha : value f (plus k) (letter false) = 0 := by
    rw [value,plus,tr_false,hf]
  have hb : value f (plus k) (letter true) = 0 := by
    rw [value,plus,tr_true,map_zero,map_zero]
  have hc : value g (minus k) (letter true) = 0 := by
    rw [value,minus,tr_true,map_zero,map_zero]
  have hd : value f (plus k) ⁅letter false,pair s false⁆ = 0 := by
    rw [value,Chart.tr_comm_right _ _ _ (ht_pair k s false),ht_false,zpow_zero]
    change f (entry k ((plus k).tr (pair s false) - (plus k).tr (pair s false))) = _
    rw [sub_self,map_zero,map_zero]
  have he : value g (minus k) (letter false) = g (entry k (marker k)) := by
    rw [value,minus,tr_false]
  simp only [eval,cup,ha,hb,hc,hd,he,zero_mul,mul_zero,opposite,ht_pair,
    neg_zero,zpow_zero,one_mul,sub_zero,add_zero,zero_sub]
  rfl

theorem separates {s t : Bits} (h : ¬ exceptional k s t) :
    ∃ c : P Bool → P Bool → RatK k, Closed c ∧
      eval c (letter false) (pair s false) (letter true) (pair s true) ≠
      eval c (letter false) (pair t false) (letter true) (pair t true) := by
  obtain ⟨f,hf,hst⟩ := separate_code k h
  obtain ⟨g,hg⟩ := separate_marker k
  refine ⟨cup f g,closed f g,?_⟩
  rw [on_handle f g hf,on_handle f g hf,Ne,neg_inj]
  exact fun he => hst (mul_right_cancel₀ hg he)

end Parafree.Pro.Homology.Lamp
