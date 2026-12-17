module

public import Parafree.HmlFiniteComparison
public import Parafree.HmlPaths
import Lean.Elab.Tactic.Omega

/-!
# Finite subrepresentations containing prescribed coefficient vectors
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cover

open CategoryTheory Finsupp Family groupHomology

variable {Q R : Type} [Group Q] [CommRing R] {M N : Rep.{0} R Q}

theorem finite_sub [Finite Q] [Finite R] (M : Rep.{0} R Q) (S : Finset M) :
    ∃ (U : Rep.{0} R Q) (f : U ⟶ M), Finite U ∧ Mono f ∧
      ∀ m ∈ S, ∃ u, f.hom u = m := by
  let v : Q × S → M := fun w => M.ρ w.1 w.2.val
  let W := Submodule.span R (Set.range v)
  have hc (q : Q) : W ≤ W.comap (M.ρ q) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨t,s⟩,rfl⟩
    change M.ρ q (M.ρ t s.val) ∈ W
    rw [← Module.End.mul_apply,← map_mul]
    exact Submodule.subset_span ⟨(q*t,s),rfl⟩
  let U := M.subrepresentation W hc
  let f := M.subtype W hc
  have hw : Module.Finite R W := Module.Finite.span_of_finite R (Set.finite_range v)
  have hu : Finite W := Module.finite_of_finite R
  refine ⟨U,f,hu,(Rep.mono_iff_injective _).mpr W.injective_subtype,fun m hm => ?_⟩
  have hm' : m ∈ W := Submodule.subset_span ⟨(1,⟨m,hm⟩),by
    change M.ρ 1 m = m
    rw [map_one,Module.End.one_apply]⟩
  exact ⟨⟨m,hm'⟩,rfl⟩

theorem finite_chains [Finite Q] [Finite R] (M : Rep.{0} R Q) {I : Type} (x : I →₀ M) :
    ∃ (U : Rep.{0} R Q) (f : U ⟶ M) (y : I →₀ U), Finite U ∧ Mono f ∧
      Finsupp.mapRange.linearMap f.hom.toLinearMap y = x := by
  classical
  obtain ⟨U,f,hu,hf,h⟩ := finite_sub M (x.support.image x)
  choose y hy using fun i : x.support => h (x i.val) (Finset.mem_image_of_mem x i.property)
  let t (i : I) := if hi : i ∈ x.support then y ⟨i,hi⟩ else 0
  let w := Finsupp.onFinset x.support t (by
    intro i hi
    by_contra hn
    exact hi (dif_neg hn))
  refine ⟨U,f,w,hu,hf,Finsupp.ext fun i => ?_⟩
  change f.hom (t i) = x i
  by_cases hi : i ∈ x.support
  · rw [show t i = y ⟨i,hi⟩ from dif_pos hi]
    exact hy _
  · rw [show t i = 0 from dif_neg hi,map_zero,Finsupp.notMem_support_iff.mp hi]

variable {G : Type} [Group G] (π : G →* Q)

theorem chain_map₂ (f : M ⟶ N) (x : G × G →₀ M) :
    chainsMap₂ (B := Rep.res π N) (MonoidHom.id G) (Rep.resMap π f) x =
      Finsupp.mapRange.linearMap f.hom.toLinearMap x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a m => simp [chainsMap₂]

theorem natural_boundary (f : M ⟶ N) (x : G × G →₀ M) :
    d₂₁ (Rep.res π N) (Finsupp.mapRange.linearMap f.hom.toLinearMap x) =
      Finsupp.mapRange.linearMap f.hom.toLinearMap (d₂₁ (Rep.res π M) x) := by
  have he {I : Type} (i : I) (m : M) :
      Finsupp.mapRange.linearMap f.hom.toLinearMap (single i m) = single i (f.hom m) :=
    Finsupp.mapRange_single (hf := f.hom.toLinearMap.map_zero)
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a m =>
    rw [he,d₂₁_single,d₂₁_single,map_add,map_sub,he,he,he]
    rw [show f.hom ((Rep.res π M).ρ a.1⁻¹ m) = (Rep.res π N).ρ a.1⁻¹ (f.hom m)
      from Rep.hom_comm_apply f _ _]

theorem supported₂ [Finite Q] [Finite R] (M : Rep.{0} R Q) (x : H2 (Rep.res π M)) :
    ∃ (U : Rep.{0} R Q) (f : U ⟶ M) (y : H2 (Rep.res π U)), Finite U ∧ Mono f ∧
        (Cover.functor π R 2).map f y = x := by
  induction x using H2_induction_on with
  | h z =>
    obtain ⟨U,f,w,hu,hf,hw⟩ := finite_chains M z.val
    have hc : w ∈ cycles₂ (Rep.res π U) := by
      have hh := natural_boundary π f w
      rw [hw,show d₂₁ (Rep.res π M) z.val = 0 from z.property] at hh
      change d₂₁ (Rep.res π U) w = 0
      refine Finsupp.ext fun i => (Rep.mono_iff_injective f).mp hf ?_
      change f.hom ((d₂₁ (Rep.res π U) w) i) = f.hom 0
      rw [map_zero]
      exact DFunLike.congr_fun hh.symm i
    refine ⟨U,f,H2π _ ⟨w,hc⟩,hu,hf,?_⟩
    change groupHomology.map (B := Rep.res π M) (MonoidHom.id G) (Rep.resMap π f) 2
      (H2π (Rep.res π U) ⟨w,hc⟩) = H2π _ z
    rw [Cosets.map_pi₂]
    apply congrArg (H2π (Rep.res π M))
    apply Subtype.ext
    exact (chain_map₂ π f w).trans hw

end Parafree.Pro.Homology.Cover
