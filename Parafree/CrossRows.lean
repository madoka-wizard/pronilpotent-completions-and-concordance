module

public import Parafree.RowSpace
public import Parafree.AugmentLift
import Lean.Elab.Tactic.Omega

/-!
# A universal row criterion for separating two group elements
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w z

open Finsupp Submodule

variable {G : Type u} [Group G] {R : Type v} [Ring R]
  {D : Type w} [DivisionRing D] {S : Type z} [Ring S]


noncomputable def rel (τ : G →* R) (t : G × G) : G →₀ R :=
  single t.1 1 + τ t.1 • single t.2 1 - single (t.1*t.2) 1

noncomputable def rows (τ : G →* R) (g : G) : Set (G →₀ R) :=
  insert (single g 1) (Set.range (rel τ))

theorem transport_rel (f : R →+* D) (τ : G →* R) (t : G × G) :
    transport f (rel τ t) = rel (f.toMonoidHom.comp τ) t := by
  have hn (a b : G →₀ R) : transport f (a-b) = transport f a - transport f b := by
    ext i
    simp [transport_apply]
  simp only [rel,hn,transport_add,transport_smul,transport_single,map_one,
    MonoidHom.comp_apply,RingHom.toMonoidHom_eq_coe]
  rfl

theorem transport_rows (f : R →+* D) (τ : G →* R) (g : G) :
    transport f '' rows τ g = rows (f.toMonoidHom.comp τ) g := by
  rw [rows,rows,Set.image_insert_eq,transport_single,map_one,← Set.range_comp]
  have he : transport f ∘ rel τ = rel (f.toMonoidHom.comp τ) := funext (transport_rel f τ)
  rw [he]

theorem evaluate_row {τ : G →* R} {x y : G} {a : R}
    (ha : a • single y 1 ∈ span R (rows τ x)) :
    ∃ b : R, ∀ {S : Type z} [Ring S] (f : R →+* S) (d : G → S),
      Cross (f.toMonoidHom.comp τ) d → f b * d x + f a * d y = 0 := by
  obtain ⟨b,v,hv,he⟩ := Submodule.mem_span_insert.mp ha
  refine ⟨-b,?_⟩
  intro S _ f d hd
  let _ : Module R S := Module.compHom S f
  let L : (G →₀ R) →ₗ[R] S := linearCombination R d
  have hL (g : G) : L (single g (1 : R)) = d g := by
    simp [L]
  have hM (r : R) (g : G) : L (r • single g 1) = f r * d g := by
    rw [map_smul,hL]
    rfl
  have hker : span R (Set.range (rel τ)) ≤ LinearMap.ker L := by
    refine span_le.mpr ?_
    rintro _ ⟨⟨g,h⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [rel,map_sub,map_add,hM,hL,hL]
    exact sub_eq_zero.mpr (hd _ _).symm
  have hh := congrArg L he
  rw [hM,map_add,hM,LinearMap.mem_ker.mp (hker hv),add_zero] at hh
  rw [map_neg,neg_mul,hh,neg_add_cancel]

theorem exists_cross_D {τ : G →* D} {x y : G}
    (hn : single y 1 ∉ span D (rows τ x)) :
    ∃ d : G → D, Cross τ d ∧ d x = 0 ∧ d y ≠ 0 := by
  obtain ⟨L,hL,hy⟩ := functional_not_mem hn
  refine ⟨fun g => L (single g 1),?_,hL _ (subset_span (Set.mem_insert _ _)),hy⟩
  intro g h
  have he := hL (rel τ (g,h)) (subset_span (Set.mem_insert_of_mem _ ⟨_,rfl⟩))
  rw [rel,map_sub,map_add,map_smul,smul_eq_mul,sub_eq_zero] at he
  exact he.symm

theorem exists_cross_of_fraction {τ : G →* R} {x y : G}
    {f : R →+* D} (hi : Function.Injective f) (hf : ∀ a, Left f.range a)
    (hn : ∀ a : R, a ≠ 0 → a • single y 1 ∉ span R (rows τ x)) :
    ∃ d : G → D, Cross (f.toMonoidHom.comp τ) d ∧ d x = 0 ∧ d y ≠ 0 := by
  apply exists_cross_D
  intro h
  have hh : transport f (single y (1 : R)) ∈ span D (transport f '' rows τ x) := by
    rw [transport_single,map_one,transport_rows];exact h
  obtain ⟨a,ha,ha'⟩ := transport_mem hi hf hh
  exact hn a ha ha'

end Parafree.Fractions
