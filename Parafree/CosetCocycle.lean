module

public import Parafree.FiberAction
public import Mathlib.GroupTheory.SemidirectProduct
import Lean.Elab.Tactic.Omega

/-!
# Extending a cocycle over a free factor
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.Factor

universe u v w

variable {G : Type u} [Group G]

open Dehn.Extension

variable {U V J : Subgroup G} {D : Type u} [Group D] {S : Set G}
    {x y g : G} {q : G ⧸ J}

def translate (J : Subgroup G) (D : Type u) [Group D] :
    G →* MulAut ((G ⧸ J) → D) where
  toFun g :=
    { toFun := fun f q => f (g⁻¹ • q)
      invFun := fun f q => f (g • q)
      left_inv := fun f => by funext q;simp only [inv_smul_smul]
      right_inv := fun f => by funext q;simp only [smul_inv_smul]
      map_mul' := fun _ _ => rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    funext q
    change f ((1 : G)⁻¹ • q) = f q
    rw [inv_one,one_smul]
  map_mul' := by
    intro g h
    apply MulEquiv.ext
    intro f
    funext q
    change f ((g*h)⁻¹ • q) = f (h⁻¹ • g⁻¹ • q)
    rw [mul_inv_rev,mul_smul]

def Cocy (U : Subgroup G) (c : G → G ⧸ J → D) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ q, c (x*y) q = c x q * c y (x⁻¹ • q)

theorem cocycle_extension (h : Generates U V S) (he : Extends U V S)
    {c : G → G ⧸ J → D} (hc : Cocy (J := J) U c) :
    ∃ d : G → G ⧸ J → D, Cocy (J := J) V d ∧ (∀ x ∈ U, d x = c x) ∧ ∀ x ∈ S, d x = 1 := by
  let X := ((G ⧸ J) → D) ⋊[translate J D] G
  let F (x : G) : X := ⟨c x,x⟩
  let z (x : G) : X := ⟨1,x⟩
  have hf : Law U F := fun x hx y hy => SemidirectProduct.ext (funext (hc _ hx _ hy)) rfl
  obtain ⟨k,hl,hu,hs⟩ := he X F z hf
  have hk : ∀ x ∈ V, (k x).right = x := by
    have hr : Law V (fun x => (k x).right) := by
      intro x hx y hy
      dsimp only
      rw [hl _ hx _ hy];rfl
    exact h.eq_law hr (k := id) (fun _ _ _ _ => rfl)
      (fun x hx => by rw [hu x hx];rfl) (fun x hx => by rw [hs x hx];rfl)
  refine ⟨fun x => (k x).left,?_,(fun x hx => by dsimp only; rw [hu x hx]),
    fun x hx => by dsimp only; rw [hs x hx]⟩
  intro x hx y hy q
  dsimp only
  rw [hl x hx y hy,SemidirectProduct.mul_left,hk x hx]
  rfl

theorem Cocy.one {c : G → G ⧸ J → D} (hc : Cocy (J := J) V c) (q : G ⧸ J) : c 1 q = 1 := by
  have he := hc _ V.one_mem _ V.one_mem q
  rw [one_mul,inv_one,one_smul] at he
  exact (mul_left_cancel ((mul_one _).trans he)).symm

theorem Cocy.at_start {c : G → G ⧸ J → D} (hc : Cocy (J := J) V c)
    (hj : J ≤ V) : Law J (fun x => c x (start J)) := by
  intro x hx y hy
  dsimp only
  rw [hc _ (hj hx) _ (hj hy),show x⁻¹ • start J = start J from
    Fractions.start_fixed J ⟨_,J.inv_mem hx⟩]

theorem Cocy.vanish {c : G → G ⧸ J → D} (hc : Cocy (J := J) V c)
    (hg : g ∈ V) (hx : x ∈ V) (hj : g*x*g⁻¹ ∈ J)
    (hz : c x (g⁻¹ • start J) = 1) : c (g*x*g⁻¹) (start J) = 1 := by
  have h := hc _ (V.mul_mem (V.mul_mem hg hx) (V.inv_mem hg)) _ hg (start J)
  rw [inv_mul_cancel_right,hc _ hg _ hx,hz,mul_one,
    show (g*x*g⁻¹)⁻¹ • start J = start J from Fractions.start_fixed J ⟨_,J.inv_mem hj⟩] at h
  exact (mul_right_cancel ((one_mul _).trans h)).symm

end Parafree.Coherence.Factor
