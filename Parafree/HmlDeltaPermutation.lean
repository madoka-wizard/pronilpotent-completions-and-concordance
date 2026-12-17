module

public import Parafree.HmlDeltaSequence
public import Parafree.FreeProjective
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## A free module on orbit representatives and the stabilizer ideals
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits Relative MulAction Bounds
open scoped MonoidAlgebra Classical

variable {G X I : Type} [Group G] [MulAction G X]

structure Reps (G X I : Type) [Group G] [MulAction G X] where
  point : I → X
  code : X → I
  move : X → G
  hit : ∀ x, move x • point (code x) = x
  at_point : ∀ (g : G) i, code (g • point i) = i

namespace Reps

theorem exists_reps (G X : Type) [Group G] [MulAction G X] :
    Nonempty (Reps G X (orbitRel.Quotient G X)) := by
  let c (x : X) := Quotient.mk (orbitRel G X) x
  have hh (x : X) : ∃ g : G, g • (c x).out = x :=
    Quotient.exact (Quotient.out_eq (c x)).symm
  choose t ht using hh
  refine ⟨⟨Quotient.out,c,t,ht,fun g i => ?_⟩⟩
  exact (Quotient.sound (show (orbitRel G X) (g • i.out) i.out from ⟨g,rfl⟩)).trans
    (Quotient.out_eq i)

variable (s : Reps G X I)

theorem code_smul (g : G) (x : X) : s.code (g • x) = s.code x := by
  calc
    _ = s.code (g • (s.move x • s.point (s.code x))) := by rw [s.hit]
    _ = _ := by rw [← mul_smul,s.at_point]

abbrev U (i : I) := stabilizer G (s.point i)

abbrev Relations := Π₀ i, ideal ℤ (s.U i)

def place : s.Relations →ₗ[ℤ[G]] (I →₀ ℤ[G]) :=
  (DFinsupp.lsum ℕ) fun i =>
    (Finsupp.lsingle i).comp (ideal ℤ (s.U i)).subtype

theorem place_one (i : I) (u : ideal ℤ (s.U i)) :
    s.place (DFinsupp.single i u) = Finsupp.single i u.val := by simp [place]

theorem place_apply (x : s.Relations) (i : I) : s.place x i = (x i).val := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha j u v _ _ ih =>
    rw [map_add,place_one,Finsupp.add_apply,ih,DFinsupp.add_apply,Submodule.coe_add]
    by_cases h : j = i
    · subst j;simp
    · simp [h]

theorem place_injective : Function.Injective s.place := by
  intro x y he
  apply DFinsupp.ext
  intro i
  exact Subtype.ext ((s.place_apply x i).symm.trans ((DFunLike.congr_fun he i).trans
    (s.place_apply y i)))

abbrev Target (G X : Type) [Group G] [MulAction G X] :=
  (Rep.ofMulAction ℤ G X).ρ.asModule

def atPoint (G : Type) [Group G] [MulAction G X] (x : X) : Target G X :=
  (Rep.ofMulAction ℤ G X).ρ.asModuleEquiv.symm (pt x)

def present : (I →₀ ℤ[G]) →ₗ[ℤ[G]] Target G X :=
  Finsupp.linearCombination ℤ[G] fun i => atPoint G (s.point i)

theorem present_atom (i : I) (g : G) :
    s.present (Finsupp.single i (unitVec ℤ g)) = atPoint G (g • s.point i) := by
  rw [present,Finsupp.linearCombination_single,atPoint,atPoint]
  rw [← Representation.asModuleEquiv_symm_map_rho]
  exact congrArg (Rep.ofMulAction ℤ G X).ρ.asModuleEquiv.symm
    (Representation.ofMulAction_single g (s.point i) 1)

end Reps

end Parafree.Adic.Delta

end

/-!
## The exact presentation of a permutation representation by its stabilizers
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits Relative MulAction Bounds
open scoped MonoidAlgebra Classical

variable {G X I : Type} [Group G] [MulAction G X]

namespace Reps

variable (s : Reps G X I)

def back : Target G X →+ (I →₀ ℤ[G]) :=
  (Delta.eval fun x => Finsupp.single (s.code x) (unitVec ℤ (s.move x))).toAddMonoidHom.comp
    (Rep.ofMulAction ℤ G X).ρ.asModuleEquiv.toAddEquiv.toAddMonoidHom

theorem back_pt (x : X) : s.back (atPoint G x) =
    Finsupp.single (s.code x) (unitVec ℤ (s.move x)) := by
  change Delta.eval _ ((Rep.ofMulAction ℤ G X).ρ.asModuleEquiv (atPoint G x)) = _
  rw [atPoint,LinearEquiv.apply_symm_apply,eval_pt]

theorem present_onto : Function.Surjective s.present := by
  intro v
  obtain ⟨z,rfl⟩ := (Rep.ofMulAction ℤ G X).ρ.asModuleEquiv.symm.surjective v
  let l := (Rep.ofMulAction ℤ G X).ρ.asModuleEquiv.symm
  refine ⟨s.back (l z),pt_span (P := fun w => s.present (s.back (l w)) = l w)
    ?_ ?_ ?_ ?_ z⟩
  · simp
  · intro x
    change s.present (s.back (atPoint G x)) = atPoint G x
    rw [back_pt,present_atom,s.hit]
  · intro a b ha hb;rw [map_add,map_add,map_add,ha,hb]
  · intro r a ha;rw [map_zsmul,map_zsmul,map_zsmul,ha]

theorem annihilate (i : I) (a : ideal ℤ (s.U i)) :
    s.present (Finsupp.single i a.val) = 0 := by
  refine ideal_induction ℤ (fun x : ideal ℤ (s.U i) =>
    s.present (Finsupp.single i x.val) = 0) ?_ ?_ ?_ ?_ a
  · intro x
    change s.present (Finsupp.single i (unitVec ℤ x.val - 1)) = 0
    rw [Finsupp.single_sub,map_sub,present_atom,mem_stabilizer_iff.mp x.property,
      ← unitVec_one (G := G) ℤ,present_atom,one_smul,sub_self]
  · simp
  · intro a b ha hb;rw [Submodule.coe_add,Finsupp.single_add,map_add,ha,hb,add_zero]
  · intro r x hx;rw [Submodule.coe_smul,← Finsupp.smul_single,map_smul,hx,smul_zero]

theorem present_place (x : s.Relations) : s.present (s.place x) = 0 := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha i u v _ _ ih => rw [map_add,map_add,place_one,annihilate,ih,add_zero]

theorem atom_diff (i : I) (g : G) : Finsupp.single i (unitVec ℤ g) -
    s.back (s.present (Finsupp.single i (unitVec ℤ g))) ∈ LinearMap.range s.place := by
  let a := s.move (g • s.point i)
  have he : a • s.point i = g • s.point i := by
    have hh := s.hit (g • s.point i)
    rwa [s.at_point] at hh
  have hm : a⁻¹*g ∈ s.U i := by rw [U,mem_stabilizer_iff,mul_smul,inv_smul_eq_iff,he]
  have h := ideal_mul ℤ (unitVec ℤ a) (mem_ideal ℤ hm)
  rw [difference,mul_sub,mul_one,← unitVec_mul,mul_inv_cancel_left] at h
  refine ⟨DFinsupp.single i ⟨_,h⟩,?_⟩
  rw [place_one,present_atom,back_pt,s.at_point,← Finsupp.single_sub]

theorem exact_presentation : Function.Exact s.place s.present := by
  have hi (v : I →₀ ℤ[G]) : v - s.back (s.present v) ∈ LinearMap.range s.place := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add,map_add,add_sub_add_comm]
      exact add_mem ha hb
    | single i r =>
      refine ring_induction ℤ (fun r => Finsupp.single i r -
        s.back (s.present (Finsupp.single i r)) ∈ LinearMap.range s.place)
        (s.atom_diff i) ?_ ?_ r
      · intro a b ha hb
        rw [Finsupp.single_add,map_add,map_add,add_sub_add_comm]
        exact add_mem ha hb
      · intro a b hb
        rw [← Finsupp.smul_single,map_zsmul,map_zsmul,← smul_sub]
        exact (LinearMap.range s.place).toAddSubgroup.zsmul_mem hb a
  intro v
  constructor
  · intro hv
    have h := hi v
    rw [hv,map_zero,sub_zero] at h
    exact h
  · rintro ⟨x,rfl⟩
    exact s.present_place x

end Reps

end Parafree.Adic.Delta

end

/-!
## The dimension of a permutation module with cyclic stabilizers
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits Relative MulAction Bounds
open scoped MonoidAlgebra Classical

variable {G X I : Type} [Group G] [MulAction G X]

set_option maxHeartbeats 850000 in
theorem perm_bound (h : NoFiniteSubgroups G) (hc : ∀ x : X, IsCyclic (stabilizer G x)) :
    HasProjectiveDimensionLT (Rep.ofMulAction ℤ G X) 2 := by
  obtain ⟨s⟩ := Reps.exists_reps G X
  have hi (i : orbitRel.Quotient G X) : Module.Projective ℤ[G] (ideal ℤ (s.U i)) := by
    let _ := h.free_cyclic (s.U i) (hc (s.point i))
    exact projective_ideal _ _
  let _ : Module.Projective ℤ[G] s.Relations := by unfold Reps.Relations;infer_instance
  have hs := shortExact ℤ G (M := s.Relations) (N := orbitRel.Quotient G X →₀ ℤ[G])
    (P := Reps.Target G X) (f := s.place) (g := s.present) s.exact_presentation s.place_injective s.present_onto
  have ht := (hs.hasProjectiveDimensionLT_X₃_iff 0
    (projective_rep ℤ G (orbitRel.Quotient G X →₀ ℤ[G]))).mpr
    (projective_iff_hasProjectiveDimensionLT_one.mp (projective_rep ℤ G s.Relations))
  exact @hasProjectiveDimensionLT_of_iso _ _ _ _ _ (Rep.unitIso (Rep.ofMulAction ℤ G X)).symm 2 ht

end Parafree.Adic.Delta

end
