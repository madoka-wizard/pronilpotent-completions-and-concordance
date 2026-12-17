module

public import Parafree.LeftFractions
import Lean.Elab.Tactic.Omega

/-!
# Transporting a faithful graph from a left Ore subring to its division closure
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {D : Type v} [DivisionRing D] {E : Type w} [DivisionRing E]
  {S : Subring D} {x y : D} {X Y : E}


structure Bridge (S : Subring D) (E : Type w) [DivisionRing E] where
  rel : D → E → Prop
  dom : ∀ a A, rel a A → a ∈ S
  onto : ∀ a ∈ S, ∃ A, rel a A
  zero : rel 0 0
  one : rel 1 1
  add : ∀ {a A b B}, rel a A → rel b B → rel (a+b) (A+B)
  neg : ∀ {a A}, rel a A → rel (-a) (-A)
  mul : ∀ {a A b B}, rel a A → rel b B → rel (a*b) (A*B)
  eq_zero : ∀ {a A}, rel a A → (a = 0 ↔ A = 0)
  ore : LeftOre S

namespace Bridge

variable (B : Bridge S E)

theorem unique {Z : E} (h : B.rel x X) (k : B.rel x Z) : X = Z :=
  by simpa only [← sub_eq_add_neg,sub_eq_zero] using ((B.eq_zero (B.add h (B.neg k))).mp (add_neg_cancel x))

def Rel (x : D) (X : E) : Prop :=
  ∃ (a : D) (A : E), B.rel a A ∧ a ≠ 0 ∧ B.rel (a*x) (A*X)

variable {B}

theorem extend (h : B.rel x X) : B.Rel x X := ⟨1,1,B.one,one_ne_zero,B.mul B.one h⟩

theorem Rel.zero_iff (h : B.Rel x X) : x = 0 ↔ X = 0 := by
  obtain ⟨a,A,ha,ha',hh⟩ := h
  have hn := mt (B.eq_zero ha).mpr ha'
  simpa only [mul_eq_zero,ha',hn,false_or] using B.eq_zero hh

theorem Rel.add (h : B.Rel x X) (k : B.Rel y Y) : B.Rel (x+y) (X+Y) := by
  obtain ⟨a,A,ha,ha',hu⟩ := h
  obtain ⟨b,C,hb,hb',hv⟩ := k
  obtain ⟨u,h₁,h₁',v,h₂,he⟩ := B.ore a (B.dom _ _ ha) b (B.dom _ _ hb) hb'
  obtain ⟨U,hU⟩ := B.onto u h₁
  obtain ⟨V,hV⟩ := B.onto v h₂
  have eq := B.unique (B.mul hU ha) (he.symm ▸ B.mul hV hb)
  refine ⟨u*a,U*A,B.mul hU ha,mul_ne_zero h₁' ha',?_⟩
  rw [mul_add,mul_add]
  apply B.add
  · rw [mul_assoc,mul_assoc]
    exact B.mul hU hu
  rw [he,eq,mul_assoc,mul_assoc]
  exact B.mul hV hv

theorem Rel.neg (h : B.Rel x X) : B.Rel (-x) (-X) := by
  obtain ⟨a,A,ha,ha',hu⟩ := h
  exact ⟨a,A,ha,ha',by rw [mul_neg,mul_neg];exact B.neg hu⟩

theorem Rel.inv (h : B.Rel x X) : B.Rel x⁻¹ X⁻¹ := by
  by_cases hn : x = 0
  · rw [h.zero_iff.mp hn,hn,inv_zero,inv_zero];exact extend B.zero
  have hX := mt h.zero_iff.mpr hn
  obtain ⟨a,A,ha,ha',hu⟩ := h
  exact ⟨a*x,A*X,hu,mul_ne_zero ha' hn,by
    rw [mul_inv_cancel_right₀ hn,mul_inv_cancel_right₀ hX]
    exact ha⟩

theorem Rel.mul (h : B.Rel x X) (k : B.Rel y Y) : B.Rel (x*y) (X*Y) := by
  obtain ⟨a,A,ha,ha',hu⟩ := h
  obtain ⟨b,C,hb,hb',hv⟩ := k
  obtain ⟨u,h₁,h₁',v,h₂,he⟩ := B.ore _ (B.dom _ _ hu) b (B.dom _ _ hb) hb'
  obtain ⟨U,hU⟩ := B.onto u h₁
  obtain ⟨V,hV⟩ := B.onto v h₂
  have eq := B.unique (B.mul hU hu) (he.symm ▸ B.mul hV hb)
  refine ⟨u*a,U*A,B.mul hU ha,mul_ne_zero h₁' ha',?_⟩
  rw [← mul_assoc,← mul_assoc (U*A),mul_assoc u a x,mul_assoc U A X,
    he,eq,mul_assoc,mul_assoc]
  exact B.mul hV hv

theorem Rel.unique {Z : E} (h : B.Rel x X) (k : B.Rel x Z) : X = Z :=
  by simpa only [← sub_eq_add_neg,sub_eq_zero] using ((h.add k.neg).zero_iff.mp (add_neg_cancel x))

theorem total (B : Bridge S E) (hx : x ∈ Subfield.closure (S : Set D)) :
    ∃ X, B.Rel x X := by
  obtain ⟨a,ha,ha',hu⟩ := B.ore.clear hx
  obtain ⟨A,hA⟩ := B.onto _ ha
  obtain ⟨U,hU⟩ := B.onto _ hu
  have hn := mt (B.eq_zero hA).mpr ha'
  exact ⟨A⁻¹*U,a,A,hA,ha',by rw [mul_inv_cancel_left₀ hn];exact hU⟩

end Bridge

end Parafree.Fractions
