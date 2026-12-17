module

public import Parafree.HmlDeltaTensor
public import Parafree.HmlDeltaPermutation
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Direct sums of families of homomorphisms
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {I : Type} {A B C : I → ModuleCat.{0} ℤ} {D E F : ModuleCat.{0} ℤ}

abbrev Direct (A : I → ModuleCat.{0} ℤ) := Π₀ i, A i

def combine (f : ∀ i, A i ⟶ D) : Direct A →+ D :=
  DFinsupp.liftAddHom fun i => (f i).hom.toAddMonoidHom

def each (f : ∀ i, A i ⟶ B i) : Direct A →+ Direct B :=
  DFinsupp.mapRange.addMonoidHom fun i => (f i).hom.toAddMonoidHom

theorem combine_one (f : ∀ i, A i ⟶ D) (i : I) (x : A i) :
    combine f (DFinsupp.single i x) = f i x :=
  DFinsupp.liftAddHom_apply_single _ _ _

theorem each_apply (f : ∀ i, A i ⟶ B i) (x : Direct A) (i : I) :
    each f x i = f i (x i) := rfl

theorem each_one (f : ∀ i, A i ⟶ B i) (i : I) (x : A i) :
    each f (DFinsupp.single i x) = DFinsupp.single i (f i x) :=
  DFinsupp.mapRange_single (hf := fun i => map_zero (f i).hom.toAddMonoidHom)

theorem combine_comm (a : ∀ i, A i ⟶ D) (b : ∀ i, B i ⟶ E)
    (f : ∀ i, A i ⟶ B i) (g : D ⟶ E) (h : ∀ i, a i ≫ g = f i ≫ b i)
    (x : Direct A) : g (combine a x) = combine b (each f x) := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha i u v _ _ ih =>
    rw [map_add,map_add,map_add,map_add,ih,combine_one,each_one,combine_one]
    exact congrArg (· + combine b (each f v)) (DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom (h i)) u)

theorem each_injective (f : ∀ i, A i ⟶ B i) (h : ∀ i, Mono (f i)) :
    Function.Injective (each f) := by
  intro x y he
  exact DFinsupp.ext (fun i => (ModuleCat.mono_iff_injective _).mp (h i)
    (congrArg (fun z : Direct B => z i) he))

theorem each_lift (f : ∀ i, A i ⟶ B i) (x : Direct B)
    (h : ∀ i, ∃ y, f i y = x i) : ∃ y, each f y = x := by
  induction x using DFinsupp.induction with
  | h0 => exact ⟨0,map_zero _⟩
  | ha i u v hv _ ih =>
    obtain ⟨y,hy⟩ := h i
    rw [DFinsupp.add_apply,hv,add_zero,DFinsupp.single_eq_same] at hy
    obtain ⟨z,hz⟩ := ih (fun j => by
      by_cases hj : i = j
      · subst j;exact ⟨0,(map_zero _).trans hv.symm⟩
      · simpa only [DFinsupp.add_apply,DFinsupp.single_eq_of_ne (Ne.symm hj),zero_add] using h j)
    exact ⟨DFinsupp.single i y + z,by rw [map_add,each_one,hy,hz]⟩

end Parafree.Adic.Delta

end

/-!
## Comparison of kernels on a direct sum
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {I : Type} {A B C : I → ModuleCat.{0} ℤ} {D E F : ModuleCat.{0} ℤ}

theorem compare_kernel (f : ∀ i, A i ⟶ B i) (g : ∀ i, B i ⟶ C i)
    (j : D ⟶ E) (k : E ⟶ F)
    (a : ∀ i, A i ⟶ D) (b : ∀ i, B i ⟶ E) (c : ∀ i, C i ⟶ F)
    (hf : ∀ i, Mono (f i)) (hj : Mono j)
    (hex : ∀ i (x : B i), g i x = 0 → ∃ y, f i y = x) (hjk : j ≫ k = 0)
    (h₁ : ∀ i, a i ≫ j = f i ≫ b i) (h₂ : ∀ i, b i ≫ k = g i ≫ c i)
    (hb : Function.Bijective (combine b)) (hc : Function.Injective (combine c)) :
    Function.Bijective (combine a) := by
  constructor
  · intro x y he
    apply each_injective f hf
    apply hb.1
    rw [← combine_comm _ _ _ _ h₁,← combine_comm _ _ _ _ h₁,he]
  · intro z
    obtain ⟨x,hx⟩ := hb.2 (j z)
    have h : each g x = 0 := by
      apply hc
      rw [← combine_comm _ _ _ _ h₂,hx,← ModuleCat.comp_apply,hjk,map_zero]
      rfl
    obtain ⟨y,hy⟩ := each_lift f x (fun i => hex i _ (congrArg (fun v : Direct C => v i) h))
    exact ⟨y,(ModuleCat.mono_iff_injective _).mp hj
      ((combine_comm _ _ _ _ h₁ _).trans ((congrArg (combine b) hy).trans hx))⟩

end Parafree.Adic.Delta

end

/-!
## Permutation coefficients at a point and the orbit inclusions
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open groupHomology Pro.Dimension
open scoped MonoidAlgebra TensorProduct

variable {G X I : Type} [Group G] [MulAction G X]

attribute [local instance 2100] Rep.hV2

abbrev atom (x : X) (M : Rep.{0} ℤ G) : M →ₗ[ℤ] Perm X M :=
  TensorProduct.mk ℤ _ M (pt x)

theorem atom_action (g : G) (x : X) (M : Rep.{0} ℤ G) (m : M) :
    (Perm X M).ρ g (atom x M m) = atom (g • x) M (M.ρ g m) := by
  change TensorProduct.map (Representation.ofMulAction ℤ G X g) (M.ρ g)
    (pt x ⊗ₜ[ℤ] m) = pt (g • x) ⊗ₜ[ℤ] (M.ρ g m)
  rw [TensorProduct.map_tmul,pt,Representation.ofMulAction_single]

theorem atom_augment (x : X) (M : Rep.{0} ℤ G) (m : M) :
    (augment X M).hom (atom x M m) = m := by
  change TensorProduct.lid ℤ M (((sum X).rTensor M) (pt x ⊗ₜ[ℤ] m)) = m
  rw [LinearMap.rTensor_tmul,sum_pt,TensorProduct.lid_tmul]
  exact @one_smul ℤ M _ M.hV2.toDistribMulAction.toMulAction m

theorem atom_map {M N : Rep.{0} ℤ G} (x : X) (f : M ⟶ N) (m : M) :
    (Rep.ofMulAction ℤ G X ◁ f).hom (atom x M m) = atom x N (f.hom m) := rfl

theorem shift_tmul {k A B : Type} [CommRing k] [AddCommGroup A] [AddCommGroup B]
    [Module k A] [Module k B] (r : k) (a : A) (b : B) :
    (r • a) ⊗ₜ[k] b = a ⊗ₜ[k] (r • b) := TensorProduct.smul_tmul _ _ _

theorem perm_span (M : Rep.{0} ℤ G) {P : Perm X M → Prop} (zero : P 0)
    (plus : ∀ a b, P a → P b → P (a+b))
    (atoms : ∀ (x : X) (m : M), P (atom x M m)) (v : Perm X M) : P v := by
  change TensorProduct ℤ ℤ[X] M at v
  induction v using TensorProduct.induction_on with
  | zero => exact zero
  | add x y hx hy => exact plus _ _ hx hy
  | tmul a m =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => rwa [TensorProduct.zero_tmul]
    | add a b ha hb => rw [TensorProduct.add_tmul];exact plus _ _ ha hb
    | single x n =>
      have he : MonoidAlgebra.single x n = n • pt x := by
        simp only [pt,MonoidAlgebra.smul_single',mul_one]
      rw [he,shift_tmul]
      exact atoms x _

/-- Orbit representatives with the stabilizer named explicitly. -/
structure SystemOfReps (G X I : Type) [Group G] [MulAction G X] (H : I → Subgroup G)
    extends Reps G X I where
  stab : ∀ i, H i = toReps.U i

namespace SystemOfReps

variable {H : I → Subgroup G} (s : SystemOfReps G X I H)

def enter (M : Rep.{0} ℤ G) (i : I) :
    Rep.res (H i).subtype M ⟶ Rep.res (H i).subtype (Perm X M) :=
  Rep.ofHom ⟨atom (s.point i) M,fun g => LinearMap.ext (fun m => by
    have hg : g.val • s.point i = s.point i := MulAction.mem_stabilizer_iff.mp
      (show g.val ∈ s.U i from (s.stab i) ▸ g.property)
    exact (by rw [atom_action,hg] :
      (Perm X M).ρ g.val (atom (s.point i) M m) = atom (s.point i) M (M.ρ g.val m)).symm)⟩

abbrev corner (M : Rep.{0} ℤ G) (n : ℕ) (i : I) :=
  groupHomology.map (B := Perm X M) (H i).subtype (s.enter M i) n

end SystemOfReps

end Parafree.Adic.Delta

end

/-!
## Zeroth homology via invariant linear maps
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open groupHomology Pro.Dimension
open scoped MonoidAlgebra TensorProduct

attribute [local instance 2100] Rep.hV2

variable {G X I : Type} [Group G] [MulAction G X]

theorem h0_move (M : Rep.{0} ℤ G) (g : G) (m : M) : H0π M (M.ρ g m) = H0π M m := by
  apply (ModuleCat.mono_iff_injective (H0Iso M).hom).mp inferInstance
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,H0π_comp_H0Iso_hom]
  exact Representation.Coinvariants.mk_self_apply M.ρ g m

variable {V : Type} [AddCommGroup V]

def h0lift (M : Rep.{0} ℤ G) (f : M →ₗ[ℤ] V) (h : ∀ (g : G) m, f (M.ρ g m) = f m) :
    groupHomology M 0 →+ V :=
  (Representation.Coinvariants.lift M.ρ f (fun g => LinearMap.ext (h g))).toAddMonoidHom.comp
    (H0Iso M).hom.hom.toAddMonoidHom

theorem h0lift_apply (M : Rep.{0} ℤ G) (f : M →ₗ[ℤ] V)
    (h : ∀ (g : G) m, f (M.ρ g m) = f m) (m : M) : h0lift M f h (H0π M m) = f m := by
  change Representation.Coinvariants.lift M.ρ f (fun g => LinearMap.ext (h g)) ((H0Iso M).hom (H0π M m)) = f m
  rw [← ModuleCat.comp_apply,H0π_comp_H0Iso_hom]
  exact Representation.Coinvariants.lift_mk _ _ _ _

theorem h0_surj (M : Rep.{0} ℤ G) : Function.Surjective (H0π M) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

end Parafree.Adic.Delta

end

/-!
## Reconstructing a map on the permutation tensor from its values on generators
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open groupHomology Pro.Dimension
open scoped MonoidAlgebra TensorProduct

attribute [local instance 2100] Rep.hV2

variable {G X I : Type} [Group G] [MulAction G X]

variable {V : Type} [AddCommGroup V]

def linear (M : Rep.{0} ℤ G) (f : M →+ V) : M →ₗ[ℤ] V where
  __ := f
  map_smul' z x := by
    have h := @Int.cast_smul_eq_zsmul ℤ M _ _ M.hV2 z x
    rw [Int.cast_id] at h
    exact (congrArg f h).trans (map_zsmul f z x)

def onAtoms (M : Rep.{0} ℤ G) (f : X → M →+ V) : Perm X M →ₗ[ℤ] V :=
  TensorProduct.lift ((Finsupp.linearCombination ℤ (fun x => linear M (f x))).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap)

theorem on_atom (M : Rep.{0} ℤ G) (f : X → M →+ V) (x : X) (m : M) :
    onAtoms M f (atom x M m) = f x m := by
  change Finsupp.linearCombination ℤ (fun y => linear M (f y)) (Finsupp.single x 1) m = _
  rw [Finsupp.linearCombination_single,one_smul]
  rfl

theorem on_invariant (M : Rep.{0} ℤ G) (f : X → M →+ V)
    (h : ∀ (g : G) x m, f (g • x) (M.ρ g m) = f x m) (g : G) (v : Perm X M) :
    onAtoms M f ((Perm X M).ρ g v) = onAtoms M f v := by
  refine perm_span M (P := fun w => onAtoms M f ((Perm X M).ρ g w) = onAtoms M f w)
    ?_ ?_ ?_ v
  · rw [map_zero]
  · intro a b ha hb;rw [map_add,map_add,map_add,ha,hb]
  · intro x m;rw [atom_action,on_atom,on_atom,h]

end Parafree.Adic.Delta

end
