module

public import Parafree.HmlDeltaCompare
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Moving the coefficient back to an orbit representative
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open groupHomology Pro.Dimension
open scoped MonoidAlgebra TensorProduct

attribute [local instance 2100] Rep.hV2

variable {G X I : Type} [Group G] [MulAction G X]
open scoped Classical

variable {H : I → Subgroup G}


abbrev family (H : I → Subgroup G) (M : Rep.{0} ℤ G) (n : ℕ) (i : I) : ModuleCat ℤ :=
  groupHomology (Rep.res (H i).subtype M) n

namespace SystemOfReps

variable (s : SystemOfReps G X I H) (M : Rep.{0} ℤ G)

def tracePoint (x : X) : M →+ Direct (family H M 0) :=
  (DFinsupp.singleAddHom (fun i => family H M 0 i) (s.code x)).comp
    ((H0π (Rep.res (H (s.code x)).subtype M)).hom.toAddMonoidHom.comp
      (M.ρ (s.move x)⁻¹).toAddMonoidHom)

theorem trace_move (i : I) (g : G) (m : M) :
    s.tracePoint M (g • s.point i) (M.ρ g m) =
      DFinsupp.single i (H0π (Rep.res (H i).subtype M) m) := by
  let a := s.move (g • s.point i)
  have he : a • s.point i = g • s.point i := by
    have hh := s.hit (g • s.point i)
    rwa [s.at_point] at hh
  have hm : a⁻¹ * g ∈ H i := by
    rw [s.stab,Reps.U,MulAction.mem_stabilizer_iff,mul_smul,inv_smul_eq_iff,he]
  let k : H i := ⟨a⁻¹*g,hm⟩
  let F (j : I) (w : M) : Direct (family H M 0) :=
    DFinsupp.single j (H0π (Rep.res (H j).subtype M) w)
  change F (s.code (g • s.point i)) (M.ρ a⁻¹ (M.ρ g m)) = F i m
  rw [s.at_point,← Module.End.mul_apply,← map_mul]
  exact congrArg (DFinsupp.single (β := fun j => family H M 0 j) i)
    (h0_move (Rep.res (H i).subtype M) k m)

theorem trace_fixed (g : G) (x : X) (m : M) :
    s.tracePoint M (g • x) (M.ρ g m) = s.tracePoint M x m := by
  let i := s.code x
  let u := s.move x
  let w := M.ρ u⁻¹ m
  have hu : u • s.point i = x := s.hit x
  have hw : M.ρ u w = m := by
    unfold w
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
  have h := s.trace_move M i (g*u) w
  rw [mul_smul,hu,map_mul,Module.End.mul_apply,hw] at h
  have h' := s.trace_move M i u w
  rw [hu,hw] at h'
  exact h.trans h'.symm

def trace : groupHomology (Perm X M) 0 →+ Direct (family H M 0) :=
  h0lift _ _ (on_invariant M (s.tracePoint M) (s.trace_fixed M))

theorem trace_eval (x : X) (m : M) :
    s.trace M (H0π (Perm X M) (atom x M m)) = s.tracePoint M x m := by
  rw [trace,h0lift_apply,on_atom]

end SystemOfReps

end Parafree.Adic.Delta

end

/-!
## Explicit inverse to the sum of orbit maps in degree zero
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open groupHomology Pro.Dimension
open scoped MonoidAlgebra TensorProduct

attribute [local instance 2100] Rep.hV2

variable {G X I : Type} [Group G] [MulAction G X]
open scoped Classical

variable {H : I → Subgroup G}


namespace SystemOfReps

variable (s : SystemOfReps G X I H) (M : Rep.{0} ℤ G)

abbrev forward (n : ℕ) : Direct (family H M n) →+ groupHomology (Perm X M) n :=
  combine (s.corner M n)

theorem forward_π (i : I) (m : M) :
    s.forward M 0 (DFinsupp.single i (H0π (Rep.res (H i).subtype M) m)) =
      H0π (Perm X M) (atom (s.point i) M m) := by
  rw [forward,combine_one]
  change ((H0π (Rep.res (H i).subtype M) ≫ s.corner M 0 i) m) = _
  rw [corner,H0π_comp_map]
  rfl

theorem trace_forward (v : Direct (family H M 0)) :
    s.trace M (s.forward M 0 v) = v := by
  induction v using DFinsupp.induction with
  | h0 => rw [map_zero,map_zero]
  | ha i u v _ _ ih =>
    rw [map_add,map_add,ih]
    obtain ⟨m,rfl⟩ := h0_surj _ u
    rw [forward_π,trace_eval]
    have h := s.trace_move M i 1 m
    rw [one_smul,map_one,Module.End.one_apply] at h
    rw [h]

theorem forward_trace (z : groupHomology (Perm X M) 0) :
    s.forward M 0 (s.trace M z) = z := by
  obtain ⟨v,rfl⟩ := h0_surj (Perm X M) z
  refine perm_span M (P := fun w => s.forward M 0 (s.trace M (H0π (Perm X M) w)) =
    H0π (Perm X M) w) ?_ ?_ ?_ v
  · simp
  · intro a b ha hb
    have hh : H0π (Perm X M) (a+b) = H0π (Perm X M) a + H0π (Perm X M) b :=
      map_add (H0π (Perm X M)).hom a b
    rw [hh,map_add,map_add,ha,hb]
  · intro x m
    rw [trace_eval]
    change s.forward M 0 (DFinsupp.single (s.code x)
      (H0π (Rep.res (H (s.code x)).subtype M) (M.ρ (s.move x)⁻¹ m))) = _
    rw [forward_π,← h0_move (Perm X M) (s.move x),atom_action,s.hit,
      ← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]

theorem at_zero : Function.Bijective (s.forward M 0) :=
  ⟨Function.LeftInverse.injective (s.trace_forward M),
    Function.RightInverse.surjective (s.forward_trace M)⟩

end SystemOfReps

end Parafree.Adic.Delta

end

/-!
## The orbit inclusions as a morphism of short complexes of bar chains
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open groupHomology Pro.Dimension
open scoped MonoidAlgebra TensorProduct

attribute [local instance 2100] Rep.hV2

variable {G X I : Type} [Group G] [MulAction G X]
open scoped Classical

variable {H : I → Subgroup G}


abbrev localSeq (S : ShortComplex (Rep.{0} ℤ G)) (U : Subgroup G) :=
  S.map (Rep.resFunctor U.subtype)

abbrev permSeq (X : Type) [MulAction G X] (S : ShortComplex (Rep.{0} ℤ G)) :=
  S.map (tensorLeft (Rep.ofMulAction ℤ G X))

namespace SystemOfReps

variable (s : SystemOfReps G X I H)

abbrev enterChain (M : Rep.{0} ℤ G) (i : I) :=
  chainsMap (B := Perm X M) (H i).subtype (s.enter M i)

theorem enter_comm {M N : Rep.{0} ℤ G} (f : M ⟶ N) (i : I) :
    (Rep.resFunctor (H i).subtype).map f ≫ s.enter N i =
      s.enter M i ≫ (Rep.resFunctor (H i).subtype).map (Rep.ofMulAction ℤ G X ◁ f) := by
  ext m
  exact (atom_map (s.point i) f m).symm

theorem chain_comm {M N : Rep.{0} ℤ G} (f : M ⟶ N) (i : I) :
    (chainsFunctor ℤ (H i)).map ((Rep.resFunctor (H i).subtype).map f) ≫ s.enterChain N i =
    s.enterChain M i ≫ (chainsFunctor ℤ G).map (Rep.ofMulAction ℤ G X ◁ f) := by
  change chainsMap (MonoidHom.id _) _ ≫ chainsMap _ _ = chainsMap _ _ ≫ chainsMap (MonoidHom.id _) _
  rw [← chainsMap_comp,← chainsMap_comp]
  exact congrArg (chainsMap (B := Perm X N) (H i).subtype) (s.enter_comm f i)

theorem corner_comm {M N : Rep.{0} ℤ G} (f : M ⟶ N) (n : ℕ) (i : I) :
    s.corner M n i ≫ (groupHomology.functor ℤ G n).map (Rep.ofMulAction ℤ G X ◁ f) =
    (groupHomology.functor ℤ (H i) n).map ((Rep.resFunctor (H i).subtype).map f) ≫ s.corner N n i := by
  let L := HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n
  exact (L.map_comp (s.enterChain M i) ((chainsFunctor ℤ G).map (Rep.ofMulAction ℤ G X ◁ f))).symm.trans
    ((congrArg L.map (s.chain_comm f i).symm).trans (L.map_comp _ _))

def comparison (S : ShortComplex (Rep.{0} ℤ G)) (i : I) :
    (localSeq S (H i)).map (chainsFunctor ℤ (H i)) ⟶
      (permSeq X S).map (chainsFunctor ℤ G) where
  τ₁ := s.enterChain S.X₁ i
  τ₂ := s.enterChain S.X₂ i
  τ₃ := s.enterChain S.X₃ i
  comm₁₂ := (s.chain_comm S.f i).symm
  comm₂₃ := (s.chain_comm S.g i).symm

end SystemOfReps

end Parafree.Adic.Delta

end
