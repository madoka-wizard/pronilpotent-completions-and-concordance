module

public import Parafree.HmlAllModules
import Lean.Elab.Tactic.Omega

/-!
# The balanced tensor product for the possibly noncommutative group ring
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cover

open CategoryTheory Finsupp Family
open scoped MonoidAlgebra

variable {Q R : Type} [Group Q] [CommRing R]
    (F : Rep.{0} R Q ⥤ ModuleCat.{0} R) [F.Additive]
    (M : Rep.{0} R Q) (D : Type) [AddCommGroup D]

/-- Evaluation on the regular representation, additive on both sides. -/
def evaluation : F.obj (regular R Q) →+ (M →+ F.obj M) :=
  AddMonoidHom.mk' (fun a =>
    AddMonoidHom.mk' (fun m => F.map (send M m) a) (by
      intro m n
      rw [send,map_add,F.map_add]
      rfl)) (by
        intro a b
        apply AddMonoidHom.ext
        intro m
        exact map_add (F.map (send M m)).hom a b)

/-- Here the right action of s on F(S) is F applied to right multiplication by s.
The ring S acts on M by evaluating the map S → M taking 1 to m. -/
def Balanced (b : F.obj (regular R Q) →+ (M →+ D)) : Prop :=
  ∀ (s : R[Q]) (x : F.obj (regular R Q)) (m : M),
    b (F.map (send (regular R Q) s) x) m = b x ((send M m).hom s)

theorem evaluation_balanced : Balanced F M (F.obj M) (evaluation F M) := by
  intro s x m
  change F.map (send M m) (F.map (send (regular R Q) s) x) =
    F.map (send M ((send M m).hom s)) x
  rw [← ModuleCat.comp_apply,← F.map_comp,send_comp]

variable {D}

/-- Universal property over abelian groups. It avoids any commutativity
assumption on the acting group or its group ring. -/
def IsTensor : Prop :=
  Balanced F M (F.obj M) (evaluation F M) ∧
  ∀ (D : Type) [AddCommGroup D] (b : F.obj (regular R Q) →+ (M →+ D)),
    Balanced F M D b → ∃! k : F.obj M →+ D, ∀ x m, k (evaluation F M x m) = b x m

theorem isTensor_of_comparison (z : Bits → F.obj (regular R Q))
    (h : ∀ N : Rep.{0} R Q, Function.Bijective (compare F z (M := N))) :
    IsTensor F M := by
  refine ⟨evaluation_balanced F M,fun D _ b hb => ?_⟩
  let L : (Bits →₀ M) →+ D := liftAddHom fun s => b (z s)
  let C := AddEquiv.ofBijective (compare F z (M := M)) (h M)
  let k := L.comp C.symm.toAddMonoidHom
  have hk (s : Bits) (m : M) : k (evaluation F M (z s) m) = b (z s) m := by
    change L (C.symm (F.map (send M m) (z s))) = _
    rw [← compare_single]
    exact (congrArg L (C.symm_apply_apply (single s m))).trans (liftAddHom_apply_single _ _ _)
  refine ⟨k,?_,?_⟩
  · intro x m
    obtain ⟨v,rfl⟩ := (h (regular R Q)).2 x
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,AddMonoidHom.add_apply,hx,hy]
    | single s a =>
      rw [compare_single,evaluation_balanced F M a (z s) m,hb a (z s) m,hk]
  · intro g hg
    apply AddMonoidHom.ext
    intro x
    obtain ⟨v,rfl⟩ := (h M).2 x
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | single s m =>
      rw [compare_single]
      exact (hg (z s) m).trans (hk s m).symm

theorem tensor_formula {α : Type} [Finite α] [Nontrivial α]
    {p : ℕ} [Fact p.Prime] [Finite Q] (hp : IsPGroup p Q)
    (π : P α →* Q) (e : ℕ) (he : 1 ≤ e) (V : Rep.{0} (ZMod (p^e)) Q) :
    let _ := homology_additive (ZMod (p^e)) (P α) 2
    IsTensor (Cover.functor π (ZMod (p^e)) 2) V := by
  let _ := homology_additive (ZMod (p^e)) (P α) 2
  obtain ⟨z,hz⟩ := all_modules hp π e he
  exact isTensor_of_comparison _ V z hz

end Parafree.Pro.Homology.Cover
