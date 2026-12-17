module

public import Parafree.HmlCoboundary
import Lean.Elab.Tactic.Omega

/-!
# A two-cocycle on a finitely presented group is small modulo coboundaries
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Central

open Surface Finsupp

variable {F G D : Type} [Group F] [Group G] [AddCommGroup D]

/-- A primitive on the presenting group descends if it vanishes on the relators. -/
theorem descend_primitive {π : F →* G} (hp : Function.Surjective π)
    {S : Set F} (hS : Subgroup.normalClosure S = π.ker)
    {c : G → G → D} (f : F → D) (h : ∀ x y, c (π x) (π y) = f y - f (x*y) + f x)
    (hu : f 1 = 0) (hs : ∀ s ∈ S, f s = 0) :
    ∃ t : G → D, ∀ x y, c x y = t y - t (x*y) + t x := by
  have law (x y : F) : f (x*y) = f x + f y - c (π x) (π y) := by
    rw [h]
    abel
  have left (x y : F) (hx : π x = 1) : f (x*y) = f x + f y := by
    have hc := h 1 y
    rw [map_one,one_mul,hu,sub_self,add_zero] at hc
    rw [law,hx,hc,sub_zero]
  have right (x y : F) (hy : π y = 1) : f (x*y) = f x + f y := by
    have hc := h x 1
    rw [map_one,mul_one,hu,zero_sub,neg_add_cancel] at hc
    rw [law,hy,hc,sub_zero]
  let N : Subgroup F :=
    { carrier := {x | π x = 1 ∧ f x = 0}
      one_mem' := ⟨map_one π,hu⟩
      mul_mem' := fun {x y} hx hy =>
        ⟨by rw [map_mul,hx.1,hy.1,mul_one],by rw [left x y hx.1,hx.2,hy.2,add_zero]⟩
      inv_mem' := by
        intro x hx
        have h0 := left x x⁻¹ hx.1
        rw [mul_inv_cancel,hu,hx.2,zero_add] at h0
        exact ⟨by rw [map_inv,hx.1,inv_one],h0.symm⟩ }
  have : N.Normal := by
    constructor
    intro x hx g
    change π x = 1 ∧ f x = 0 at hx
    refine ⟨by rw [map_mul,map_mul,hx.1,mul_one,map_inv,mul_inv_cancel],?_⟩
    rw [law,map_mul,hx.1,mul_one,right g x hx.1,hx.2,add_zero,← law,mul_inv_cancel,hu]
  have hn : π.ker ≤ N := by
    rw [← hS]
    exact Subgroup.normalClosure_le_normal fun x hx =>
      ⟨show x ∈ π.ker by rw [← hS]; exact Subgroup.subset_normalClosure hx,hs x hx⟩
  have eq (x y : F) (he : π x = π y) : f x = f y := by
    have hz : π (x⁻¹*y) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
    have h0 : f (x⁻¹*y) = 0 := (hn hz).2
    simpa only [mul_inv_cancel_left,h0,add_zero] using (right x (x⁻¹*y) hz).symm
  choose v hv using hp
  refine ⟨f ∘ v,fun x y => ?_⟩
  have he := h (v x) (v y)
  rw [hv,hv,eq (v x * v y) (v (x*y)) (by rw [map_mul,hv,hv,hv])] at he
  exact he

theorem finite_primitive [Group.IsFinitelyPresented G] {c : G → G → D} (hc : Closed c) :
    ∃ U : Submodule ℤ D, Module.Finite ℤ U ∧
      ∃ t : G → D ⧸ U, ∀ x y, U.mkQ (c x y) = t y - t (x*y) + t x := by
  obtain ⟨n,π,hπ,S,hfin,hS⟩ := (inferInstance : Group.IsFinitelyPresented G)
  have hc' : Closed (fun x y => c (π x) (π y)) := by
    intro x y z
    simpa only [map_mul] using hc (π x) (π y) (π z)
  obtain ⟨f,hf⟩ := free_coboundary hc'
  let U := Submodule.span ℤ (f '' insert 1 S)
  have h0 (x : FreeGroup (Fin n)) (hx : x ∈ insert (1 : FreeGroup (Fin n)) S) :
      U.mkQ (f x) = 0 :=
    (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.subset_span ⟨x,hx,rfl⟩)
  refine ⟨U,Module.Finite.span_of_finite ℤ ((hfin.insert 1).image f),?_⟩
  apply descend_primitive hπ hS (c := fun x y => U.mkQ (c x y)) (U.mkQ ∘ f)
  · intro x y
    simp only [Function.comp_apply,hf,map_add,map_sub]
  · exact h0 1 (Set.mem_insert _ _)
  · exact fun x hx => h0 x (Set.mem_insert_of_mem _ hx)

theorem evaluates_zero (w : (G × G →₀ ℤ) →+ D) (t : G → D)
    (hw : ∀ x y, w (single (x,y) 1) = t y - t (x*y) + t x)
    (x : groupHomology.cycles₂ (Surface.trivial ℤ G)) : w x.val = 0 := by
  let L := linearCombination ℤ t
  have he (z : G × G →₀ ℤ) : w z = L (Coeff.bd G z) := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z v hz hv => rw [map_add,map_add,map_add,hz,hv]
    | single i n =>
      have hn : single i n = n • single i (1 : ℤ) := by simp [smul_single]
      rw [hn,map_zsmul,map_zsmul,map_zsmul]
      apply congrArg (n • ·)
      have hd : Coeff.bd G (single i 1) =
          single i.2 1 - single (i.1*i.2) 1 + single i.1 1 :=
        groupHomology.d₂₁_single (A := Surface.trivial ℤ G) i 1
      rw [hd,hw i.1 i.2]
      simp only [L,map_add,map_sub,linearCombination_single,one_smul]
  rw [he,show Coeff.bd G x.val = 0 from x.property,map_zero]

end Parafree.Pro.Homology.Central
