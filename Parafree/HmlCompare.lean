module

public import Parafree.HmlExact
public import Parafree.HmlMain
import Lean.Elab.Tactic.Omega

/-!
# Comparing homology with a direct sum of copies of the coefficient module
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cover

open CategoryTheory Finsupp Family
open scoped MonoidAlgebra

variable {Q R : Type} [Group Q] [CommRing R] {M N : Rep.{0} R Q}

abbrev regular (R Q : Type) [CommRing R] [Group Q] := Rep.leftRegular R Q

abbrev send (M : Rep.{0} R Q) (m : M) : regular R Q ⟶ M :=
  (Rep.leftRegularHomEquiv M).symm m

theorem send_one (m : M) : (send M m).hom (MonoidAlgebra.single 1 1) = m := by
  rw [send,Rep.leftRegularHomEquiv_symm_single,map_one,Module.End.one_apply]

theorem send_unique (f : regular R Q ⟶ M) : send M (f.hom (MonoidAlgebra.single 1 1)) = f := by
  obtain ⟨m,rfl⟩ := (Rep.leftRegularHomEquiv M).symm.surjective f
  rw [send_one]

theorem send_comp (f : M ⟶ N) (m : M) : send M m ≫ f = send N (f.hom m) := by
  have he := send_unique (send M m ≫ f)
  change send N (f.hom ((send M m).hom (MonoidAlgebra.single 1 1))) = _ at he
  rwa [send_one,eq_comm] at he

def aug (R Q : Type) [CommRing R] [Group Q] : regular R Q ⟶ Surface.trivial R Q :=
  send _ (1 : R)

theorem aug_surj : Function.Surjective (aug R Q).hom := by
  intro r
  exact ⟨(r : R) • MonoidAlgebra.single (1 : Q) (1 : R),by
    rw [map_smul,aug,send_one]
    exact mul_one (r : R)⟩

abbrev push (f : M ⟶ N) : (Bits →₀ M) →+ (Bits →₀ N) :=
  Finsupp.mapRange.addMonoidHom f.hom.toLinearMap.toAddMonoidHom

theorem push_single (f : M ⟶ N) (s : Bits) (m : M) : push f (single s m) = single s (f.hom m) :=
  Finsupp.mapRange_single (hf := f.hom.toLinearMap.toAddMonoidHom.map_zero)

theorem push_surj (f : M ⟶ N) (hf : Function.Surjective f.hom) :
    Function.Surjective (push f) := Finsupp.mapRange_surjective _ (map_zero f.hom) hf

variable (F : Rep.{0} R Q ⥤ ModuleCat.{0} R) [F.Additive] (z : Bits → F.obj (regular R Q))

def compare : (Bits →₀ M) →+ F.obj M :=
  liftAddHom fun s => AddMonoidHom.mk' (fun m => F.map (send M m) (z s)) (by
    intro m n
    rw [send,map_add,F.map_add]
    rfl)

theorem compare_single (s : Bits) (m : M) :
    compare F z (single s m) = F.map (send M m) (z s) :=
  liftAddHom_apply_single _ _ _

theorem commute (f : M ⟶ N) (x : Bits →₀ M) :
    F.map f (compare F z x) = compare F z (push f x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single s m =>
    rw [compare_single,push_single,compare_single,← ModuleCat.comp_apply,← F.map_comp,send_comp]

def Onto (M : Rep.{0} R Q) : Prop := Function.Surjective (compare F z (M := M))
def InjectiveAt (M : Rep.{0} R Q) : Prop := Function.Injective (compare F z (M := M))

theorem onto_image (f : M ⟶ N) (hf : Function.Surjective (F.map f)) (h : Onto F z M) :
    Onto F z N := by
  intro y
  obtain ⟨w,rfl⟩ := hf y
  obtain ⟨x,rfl⟩ := h w
  exact ⟨push f x,(commute F z f x).symm⟩

section Basis

variable {n : ℕ} (T : Rep.{0} (ZMod n) Q ⥤ ModuleCat.{0} (ZMod n)) [T.Additive]
    (v : Bits → T.obj (regular (ZMod n) Q))

theorem base_comparison (b : Module.Basis Bits (ZMod n) (T.obj (Surface.trivial (ZMod n) Q)))
    (h : ∀ s, T.map (aug (ZMod n) Q) (v s) = b s) :
    Function.Bijective (compare T v (M := Surface.trivial (ZMod n) Q)) := by
  let c := compare T v (M := Surface.trivial (ZMod n) Q)
  have he : c = b.repr.symm.toLinearMap.toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | single s m =>
      have he₁ : c (single s 1) = b s := (compare_single T v s _).trans (h s)
      have hm : single s m = (m : ZMod n) • single s (1 : ZMod n) := by
        rw [smul_single,smul_eq_mul,mul_one]
      rw [hm,ZMod.map_smul c,he₁]
      change _ = b.repr.symm ((m : ZMod n) • single s 1)
      rw [map_smul,← b.repr_self s,LinearEquiv.symm_apply_apply]
  change Function.Bijective c
  rw [he]
  exact b.repr.symm.bijective

end Basis

end Parafree.Pro.Homology.Cover
