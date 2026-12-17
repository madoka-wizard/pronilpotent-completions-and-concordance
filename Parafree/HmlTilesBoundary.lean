module

public import Parafree.HmlStarPath
public import Parafree.HmlDeltaSequence
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The cellular chains of a product of two oriented trees
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Tiles

open Adic Adic.Delta CategoryTheory CategoryTheory.Limits
open scoped MonoidAlgebra

variable {V W : Type} (T : RootedTree V) (U : RootedTree W)

abbrev Line := (T.Edge × W) ⊕ (V × U.Edge)
abbrev Square := T.Edge × U.Edge

abbrev horiz (e : T.Edge) (y : W) : ℤ[Line T U] := pt (Sum.inl (e,y))
abbrev vert (x : V) (f : U.Edge) : ℤ[Line T U] := pt (Sum.inr (x,f))

def ends : Line T U → kernel (V × W)
  | .inl (e,y) => diff (T.dst e,y) (T.src e,y)
  | .inr (x,f) => diff (x,U.dst f) (x,U.src f)

def boundary : ℤ[Line T U] →ₗ[ℤ] kernel (V × W) := Delta.eval (ends T U)

theorem boundary_h (e : T.Edge) (y : W) :
    boundary T U (horiz T U e y) = diff (T.dst e,y) (T.src e,y) :=
  Delta.eval_pt (ends T U) (Sum.inl (e,y))

theorem boundary_v (x : V) (f : U.Edge) :
    boundary T U (vert T U x f) = diff (x,U.dst f) (x,U.src f) :=
  Delta.eval_pt (ends T U) (Sum.inr (x,f))

def sides (p : Square T U) : ℤ[Line T U] :=
  horiz T U p.1 (U.dst p.2) - horiz T U p.1 (U.src p.2) -
  (vert T U (T.dst p.1) p.2 - vert T U (T.src p.1) p.2)

def border : ℤ[Square T U] →ₗ[ℤ] ℤ[Line T U] := Delta.eval (sides T U)

theorem border_pt (e : T.Edge) (f : U.Edge) :
    border T U (pt (e,f)) =
      horiz T U e (U.dst f) - horiz T U e (U.src f) -
      (vert T U (T.dst e) f - vert T U (T.src e) f) :=
  Delta.eval_pt (sides T U) (e,f)

theorem cycle (p : ℤ[Square T U]) : boundary T U (border T U p) = 0 := by
  refine pt_span (P := fun z => boundary T U (border T U z) = 0) ?_ ?_ ?_ ?_ p
  · simp
  · rintro ⟨e,f⟩
    rw [border_pt,map_sub,map_sub,map_sub,boundary_h,boundary_h,boundary_v,boundary_v]
    apply Subtype.ext
    simp only [Submodule.coe_sub,Submodule.coe_zero,diff]
    abel
  · intro a b ha hb;rw [map_add,map_add,ha,hb,add_zero]
  · intro n a ha;rw [map_smul,map_smul,ha,smul_zero]

end Parafree.Pro.Homology.Revised.Tiles

end

/-!
## A contraction in dimensions zero and one
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Tiles

open Adic Adic.Delta CategoryTheory CategoryTheory.Limits
open scoped MonoidAlgebra

variable {V W : Type} (T : RootedTree V) (U : RootedTree W)

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

def route (label : T.Edge → A) (v : V) : A :=
  Finsupp.linearCombination ℤ label (Star.path T v)

theorem route_root (label : T.Edge → A) : route T label T.root = 0 := by
  have he : Star.path T T.root = 0 := by rw [Star.path,T.potential_root];rfl
  rw [route,he,map_zero]

theorem route_edge (label : T.Edge → A) (e : T.Edge) :
    route T label (T.dst e) = route T label (T.src e) + label e := by
  unfold route
  rw [Star.path_edge,map_add,Finsupp.linearCombination_single,one_smul]

theorem fundamental (label : T.Edge → A) (a : A →ₗ[ℤ] B) (b : V → B)
    (h : ∀ e : T.Edge, a (label e) = b (T.dst e) - b (T.src e)) (x : V) :
    a (route T label x) = b x - b T.root := by
  let f (z : V) := a (route T label z) - b z
  have he (e : T.Edge) : f (T.src e) = f (T.dst e) := by
    unfold f
    rw [route_edge,map_add,h]
    abel
  have ht := T.constant_of_edges f he x
  unfold f at ht
  rw [route_root,map_zero] at ht
  rw [sub_eq_iff_eq_add.mp ht]
  abel

def horizontal (y : W) (x : V) := route T (fun e => horiz T U e y) x
def vertical (x : V) (y : W) := route U (vert T U x) y
def strip (e : T.Edge) (y : W) := route U (fun f => pt (e,f)) y

theorem boundary_horizontal (x : V) (y : W) :
    boundary T U (horizontal T U y x) = diff (x,y) (T.root,y) := by
  have he := fundamental T (fun e => horiz T U e y) (boundary T U)
    (fun z => diff (z,y) (T.root,y))
    (fun e => (boundary_h T U e y).trans (diff_sub _ _ _).symm) x
  rwa [diff_self,sub_zero] at he

theorem boundary_vertical (x : V) (y : W) :
    boundary T U (vertical T U x y) = diff (x,y) (x,U.root) := by
  have he := fundamental U (vert T U x) (boundary T U)
    (fun z => diff (x,z) (x,U.root))
    (fun f => (boundary_v T U x f).trans (diff_sub _ _ _).symm) y
  rwa [diff_self,sub_zero] at he

def connect (p : V × W) := horizontal T U U.root p.1 + vertical T U p.1 p.2

theorem connect_ends (p : V × W) :
    boundary T U (connect T U p) = diff p (T.root,U.root) := by
  rw [connect,map_add,boundary_horizontal,boundary_vertical]
  apply Subtype.ext
  simp only [Submodule.coe_add,diff,Prod.mk.eta]
  abel

theorem onto : Function.Surjective (boundary T U) := by
  intro z
  refine ⟨Delta.integrate (connect T U) z,?_⟩
  refine diff_span (T.root,U.root)
    (P := fun w => boundary T U (Delta.integrate (connect T U) w) = w) ?_ ?_ ?_ ?_ z
  · simp
  · intro p
    rw [integrate_diff,map_sub,connect_ends,connect_ends,diff_self,sub_zero]
  · intro a b ha hb;rw [map_add,map_add,ha,hb]
  · intro n a ha;rw [map_smul,map_smul,ha]

end Parafree.Pro.Homology.Revised.Tiles

end

/-!
## An explicit splitting of the cellular complex over the integers
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Tiles

open Adic Adic.Delta CategoryTheory CategoryTheory.Limits
open scoped MonoidAlgebra

variable {V W : Type} (T : RootedTree V) (U : RootedTree W)

def sweep : Line T U → ℤ[Square T U]
  | .inl (e,y) => strip T U e y
  | .inr _ => 0

def fill : ℤ[Line T U] →ₗ[ℤ] ℤ[Square T U] := Delta.eval (sweep T U)

theorem fill_h (e : T.Edge) (y : W) : fill T U (horiz T U e y) = strip T U e y :=
  Delta.eval_pt (sweep T U) (Sum.inl (e,y))

theorem fill_v (x : V) (f : U.Edge) : fill T U (vert T U x f) = 0 :=
  Delta.eval_pt (sweep T U) (Sum.inr (x,f))

theorem retract (z : ℤ[Square T U]) : fill T U (border T U z) = z := by
  refine pt_span (P := fun w => fill T U (border T U w) = w) ?_ ?_ ?_ ?_ z
  · simp
  · rintro ⟨e,f⟩
    rw [border_pt,map_sub,map_sub,map_sub,fill_h,fill_h,fill_v,fill_v,sub_zero,sub_zero]
    unfold strip
    rw [route_edge,add_sub_cancel_left]
  · intro a b ha hb;rw [map_add,map_add,ha,hb]
  · intro n a ha;rw [map_smul,map_smul,ha]

theorem border_strip (e : T.Edge) (y : W) :
    border T U (strip T U e y) = horiz T U e y -
      (connect T U (T.dst e,y) - connect T U (T.src e,y)) := by
  let b (z : W) := horiz T U e z - (vertical T U (T.dst e) z - vertical T U (T.src e) z)
  have he (f : U.Edge) : border T U (pt (e,f)) = b (U.dst f) - b (U.src f) := by
    unfold b vertical
    rw [border_pt,route_edge,route_edge]
    abel
  have hb : b U.root = horiz T U e U.root := by
    unfold b vertical
    rw [route_root,route_root,sub_zero,sub_zero]
  have ha : horizontal T U U.root (T.dst e) =
      horizontal T U U.root (T.src e) + horiz T U e U.root :=
    route_edge T _ _
  rw [strip,fundamental U _ (border T U) b he,hb,connect,connect]
  simp only [ha,b]
  abel

theorem contraction (z : ℤ[Line T U]) :
    border T U (fill T U z) = z - Delta.integrate (connect T U) (boundary T U z) := by
  refine pt_span (P := fun w => border T U (fill T U w) =
    w - Delta.integrate (connect T U) (boundary T U w)) ?_ ?_ ?_ ?_ z
  · simp
  · rintro (⟨e,y⟩|⟨x,f⟩)
    · change border T U (fill T U (horiz T U e y)) =
        horiz T U e y - Delta.integrate (connect T U) (boundary T U (horiz T U e y))
      rw [fill_h,boundary_h,integrate_diff,border_strip]
    change border T U (fill T U (vert T U x f)) =
      vert T U x f - Delta.integrate (connect T U) (boundary T U (vert T U x f))
    rw [fill_v,map_zero,boundary_v,integrate_diff,connect,connect]
    simp only [vertical,route_edge]
    abel
  · intro a b ha hb
    rw [map_add,map_add,map_add,map_add,ha,hb]
    abel
  · intro n a ha;rw [map_smul,map_smul,map_smul,map_smul,ha,smul_sub]

theorem exact_at : Function.Exact (border T U) (boundary T U) := by
  intro z
  constructor
  · intro hz
    exact ⟨fill T U z,by rw [contraction,hz,map_zero,sub_zero]⟩
  rintro ⟨w,rfl⟩
  exact cycle T U w

end Parafree.Pro.Homology.Revised.Tiles

end
