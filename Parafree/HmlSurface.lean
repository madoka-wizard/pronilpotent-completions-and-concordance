module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
public import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

/-!
# Surface relations and explicit bar chains in degree two
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Surface

open groupHomology Finsupp
open scoped commutatorElement

universe u v

variable {G : Type u} [Group G] (R : Type u) [CommRing R]

abbrev trivial (R G : Type u) [CommRing R] [Group G] := Rep.trivial R G R
abbrev second (R G : Type u) [CommRing R] [Group G] := groupHomology (trivial R G) 2

def square (a u : G) : G × G →₀ R := single (a,u) 1 - single (u,a) 1

def chain (a u b v : G) : G × G →₀ R :=
  square R a u + square R b v - single (⁅a,u⁆,u*a) 1 + single (⁅a,u⁆,b*v) 1

theorem vertex (x y : G) : ⁅x,y⁆ * (y*x) = x*y := by
  simp only [commutatorElement_def,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]

theorem is_cycle {a u b v : G} (h : ⁅a,u⁆ * ⁅b,v⁆ = 1) :
    chain R a u b v ∈ cycles₂ (trivial R G) := by
  have he : ⁅a,u⁆ * (b*v) = v*b := by
    rw [eq_inv_of_mul_eq_one_left h,commutatorElement_inv,vertex]
  have bd (x y : G) : d₂₁ (trivial R G) (single (x,y) 1) =
      single y (1 : R) - single (x*y) 1 + single x 1 :=
    d₂₁_single (A := trivial R G) (x,y) 1
  change d₂₁ (trivial R G) (chain R a u b v) = 0
  simp only [chain,square,map_add,map_sub,bd,he,vertex]
  abel

def cycle {a u b v : G} (h : ⁅a,u⁆ * ⁅b,v⁆ = 1) : cycles₂ (trivial R G) :=
  ⟨chain R a u b v,is_cycle R h⟩

def cls {a u b v : G} (h : ⁅a,u⁆ * ⁅b,v⁆ = 1) : second R G :=
  H2π _ (cycle R h)

variable {V : Type v} [AddCommGroup V]

def Closed (c : G → G → V) : Prop :=
  ∀ x y z, c y z - c (x*y) z + c x (y*z) - c x y = 0

def eval (c : G → G → V) (a u b v : G) : V :=
  c a u - c u a + (c b v - c v b) - c ⁅a,u⁆ (u*a) + c ⁅a,u⁆ (b*v)

variable [Module R V] {c : G → G → V}

def integrate (c : G → G → V) : (G × G →₀ R) →ₗ[R] V :=
  linearCombination R fun p => c p.1 p.2

theorem integrate_chain (a u b v : G) :
    integrate R c (chain R a u b v) = eval c a u b v := by
  simp only [chain,square,integrate,map_add,map_sub,linearCombination_single,one_smul,eval]

theorem kills_boundary (hc : Closed c) {z : G × G →₀ R}
    (hz : z ∈ boundaries₂ (trivial R G)) : integrate R c z = 0 := by
  obtain ⟨w,rfl⟩ := hz
  change integrate R c (d₃₂ (trivial R G) w) = 0
  induction w using Finsupp.induction with
  | zero => rw [map_zero,map_zero]
  | single_add a b w _ _ ih =>
    rw [map_add,map_add,ih,add_zero,d₃₂_single]
    change integrate R c (single (a.2.1,a.2.2) b - single (a.1*a.2.1,a.2.2) b +
      single (a.1,a.2.1*a.2.2) b - single (a.1,a.2.1) b) = 0
    simp only [integrate,map_sub,map_add,linearCombination_single,← smul_add,← smul_sub,hc _ _ _,
      smul_zero]

theorem integral_descends (hc : Closed c) :
    ∃ l : second R G →ₗ[R] V,
      ∀ {a u b v : G} (h : ⁅a,u⁆ * ⁅b,v⁆ = 1), l (cls R h) = eval c a u b v := by
  let q := (H2π (trivial R G)).hom
  let f := (integrate R c).comp (cycles₂ (trivial R G)).subtype
  have hq : Function.Surjective q := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hk : LinearMap.ker q ≤ LinearMap.ker f := by
    intro x hx
    exact kills_boundary R hc ((H2π_eq_zero_iff x).mp hx)
  let L := (q.ker.liftQ f hk).comp (q.quotKerEquivOfSurjective hq).symm.toLinearMap
  refine ⟨L,fun {a u b v} h => ?_⟩
  change L (q (cycle R h)) = _
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply,Submodule.liftQ_apply]
  exact integrate_chain R _ _ _ _

end Parafree.Pro.Homology.Surface
