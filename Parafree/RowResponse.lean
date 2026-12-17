module

public import Parafree.CrossRows
import Lean.Elab.Tactic.Omega

/-!
# Evaluation of a finite row on a derivation after changing coefficients
-/

@[expose] public section

noncomputable section

namespace Parafree.Fractions

universe u v w z

open Finsupp Submodule

variable {G : Type u} [Group G] {R : Type v} [Ring R]
  {D : Type w} [DivisionRing D] {S : Type z} [Ring S] {T : Type*} [Ring T]

def response (f : R →+* S) (d : G → S) : (G →₀ R) →+ S :=
  let _ : Module R S := Module.compHom S f
  (linearCombination R d).toAddMonoidHom

omit [Group G] in
theorem response_smul (f : R →+* S) (d : G → S) (a : R) (w : G →₀ R) :
    response f d (a • w) = f a * response f d w := by
  let _ : Module R S := Module.compHom S f
  exact map_smul (linearCombination R d) a w

omit [Group G] in
theorem response_single (f : R →+* S) (d : G → S) (x : G) (a : R) :
    response f d (single x a) = f a * d x := by
  let _ : Module R S := Module.compHom S f
  exact linearCombination_single R (v := d) a x

omit [Group G] in
@[simp] theorem response_one (f : R →+* S) (d : G → S) (x : G) :
    response f d (single x 1) = d x := by
  rw [response_single,map_one,one_mul]

omit [Group G] in
theorem response_change (f : R →+* S) (d : G → S) (g : S →+* T)
    (w : G →₀ R) : g (response f d w) = response (g.comp f) (g ∘ d) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w v hw hv => rw [map_add,map_add,map_add,hw,hv]
  | single x a => rw [response_single,response_single,map_mul];rfl

theorem response_vanishes {τ : G →* R} {w : G →₀ R}
    (hw : w ∈ span R (Set.range (rel τ))) (f : R →+* S) {d : G → S}
    (hd : Cross (f.toMonoidHom.comp τ) d) : response f d w = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨g,h⟩,rfl⟩ := hw
    rw [rel,map_sub,map_add,response_smul,response_one,response_one,response_one]
    exact sub_eq_zero.mpr (hd _ _).symm
  | zero => exact map_zero _
  | add w v _ _ hw hv => rw [map_add,hw,hv,add_zero]
  | smul a v _ hv => rw [response_smul,hv,mul_zero]

theorem response_detects {τ : G →* R} (f : R →+* D)
    (hi : Function.Injective f) (hf : ∀ a, Left f.range a) {w : G →₀ R}
    (hw : ∀ a : R, a ≠ 0 → a • w ∉ span R (Set.range (rel τ))) :
    ∃ d : G → D, Cross (f.toMonoidHom.comp τ) d ∧ response f d w ≠ 0 := by
  have hn : transport f w ∉ span D (transport f '' Set.range (rel τ)) := by
    intro he
    obtain ⟨a,ha,e⟩ := transport_mem hi hf he
    exact hw a ha e
  obtain ⟨L,hL,hne⟩ := functional_not_mem hn
  let d : G → D := fun x => L (single x 1)
  have he (v : G →₀ R) : response f d v = L (transport f v) := by
    induction v using Finsupp.induction_linear with
    | zero =>
      have : transport f (0 : G →₀ R) = 0 := by ext; simp [transport_apply]
      rw [this,map_zero,map_zero]
    | add v u h k => rw [map_add,transport_add,map_add,h,k]
    | single x a =>
      rw [response_single,transport_single,show single x (f a) = f a • single x 1 by
        rw [smul_single,smul_eq_mul,mul_one],map_smul,smul_eq_mul]
  refine ⟨d,fun g h => ?_,by rwa [he]⟩
  have hh := hL _ (subset_span (Set.mem_image_of_mem (transport f)
    (Set.mem_range_self (f := rel τ) (g,h))))
  rw [transport_rel,rel,map_sub,map_add,map_smul,smul_eq_mul,sub_eq_zero] at hh
  exact hh.symm

end Parafree.Fractions
