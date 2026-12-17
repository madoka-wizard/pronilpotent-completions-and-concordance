module

public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Rooted oriented trees

A vertex other than the root indexes its unique edge towards the root.
The orientation of that edge is independent of the chosen root. This
description does not require the group action to preserve the root.
-/

@[expose] public section

namespace Parafree

universe u v w

structure RootedTree (V : Type v) where
  root : V
  parent : V → V
  depth : V → ℕ
  closer : ∀ v, v ≠ root → depth (parent v) < depth v
  forward : V → Bool

namespace RootedTree

variable {V : Type v} (T : RootedTree V)

abbrev Edge := {v : V // v ≠ T.root}

def src (e : T.Edge) := if T.forward e.val then T.parent e.val else e.val

def dst (e : T.Edge) := if T.forward e.val then e.val else T.parent e.val

theorem connected (P : V → Prop) (hroot : P T.root)
    (hstep : ∀ e : T.Edge, P (T.src e) ↔ P (T.dst e)) (v : V) : P v := by
  by_cases hv : v = T.root
  · exact hv.symm ▸ hroot
  have ih := connected P hroot hstep (T.parent v)
  have he := hstep ⟨v, hv⟩
  simp only [src, dst] at he
  split at he
  · exact he.mp ih
  · exact he.mpr ih
termination_by T.depth v
decreasing_by exact T.closer v hv

variable {F : Type w} [Group F]

/-- Path product from the root, with prescribed initial value. -/
noncomputable def potential (z : F) (L : T.Edge → F) (v : V) : F := by
  classical
  exact if h : v = T.root then z else
    potential z L (T.parent v) * (if T.forward v then L ⟨v, h⟩ else (L ⟨v, h⟩)⁻¹)
termination_by T.depth v
decreasing_by exact T.closer v h

theorem potential_root (z : F) (L : T.Edge → F) : T.potential z L T.root = z := by
  rw [potential, dif_pos rfl]

theorem potential_edge (z : F) (L : T.Edge → F) (e : T.Edge) :
    T.potential z L (T.dst e) = T.potential z L (T.src e) * L e := by
  have he := potential.eq_def T z L e.val
  rw [dif_neg e.property] at he
  cases h : T.forward e.val <;> simp only [h, Bool.false_eq_true, if_true, if_false] at he
  · rw [dst, src, if_neg (by simp [h]), if_neg (by simp [h]), he, inv_mul_cancel_right]
  · rw [dst, src, if_pos h, if_pos h]
    exact he

theorem potential_unique (z : F) (L : T.Edge → F) (Q : V → F)
    (hr : Q T.root = z) (he : ∀ e, Q (T.dst e) = Q (T.src e) * L e) :
    Q = T.potential z L := by
  funext v
  refine T.connected (fun x => Q x = T.potential z L x) ?_ ?_ v
  · exact hr.trans (T.potential_root z L).symm
  · intro e
    rw [he e, T.potential_edge, mul_left_inj]

theorem constant_of_edges {A : Type w} (f : V → A)
    (he : ∀ e, f (T.src e) = f (T.dst e)) (v : V) : f v = f T.root :=
  T.connected (fun x => f x = f T.root) rfl (fun e => by rw [he]) v

/-- A group acts on vertices and on oriented edges, preserving incidence. -/
structure Compatible (K : Type u) [Group K] [MulAction K V] [MulAction K T.Edge] : Prop where
  src_smul : ∀ (k : K) (e : T.Edge), T.src (k • e) = k • T.src e
  dst_smul : ∀ (k : K) (e : T.Edge), T.dst (k • e) = k • T.dst e

end RootedTree

end Parafree
