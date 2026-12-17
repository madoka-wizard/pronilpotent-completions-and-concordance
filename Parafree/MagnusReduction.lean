module

public import Parafree.MagnusAlphabet
public import Parafree.Collect
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Finset.Max
import Lean.Elab.Tactic.Omega

/-!
# Collection and strict decrease of the finite set of possible leading words
-/

@[expose] public section

namespace Parafree.Magnus

universe u

open scoped commutatorElement

variable {α : Type u} [LinearOrder α]
variable {S : Set (Entry α)} {N : ℕ} {x y : Entry α}

def generated (S : Set (Entry α)) (N : ℕ) : Subgroup (FreeGroup α) :=
  Subgroup.closure (Entry.val '' S) ⊔ lowerCentral (FreeGroup α) N

omit [LinearOrder α] in
theorem lower_le_generated (S : Set (Entry α)) (N : ℕ) :
    lowerCentral (FreeGroup α) N ≤ generated S N := le_sup_right

omit [LinearOrder α] in
theorem val_mem_generated (N : ℕ) (hy : y ∈ S) : y.val ∈ generated S N :=
  (show Subgroup.closure (Entry.val '' S) ≤ generated S N from le_sup_left)
    (Subgroup.subset_closure ⟨y,hy,rfl⟩)

theorem Derived.mem (hS : Code S N) (hx : First S x) (h : Derived S x y) :
    y.val ∈ generated (nextCode S x N) N := by
  rcases le_or_gt y.word.length N with hl | hl
  · exact val_mem_generated N (show y ∈ nextCode S x N from ⟨h,hl⟩)
  · apply lower_le_generated
    exact Subgroup.lowerCentralSeries_antitone ⊤ (show N ≤ y.word.length-1 by omega)
      (h.lead hS hx).mem

theorem Code.stable (hS : Code S N) (hx : First S x) :
    ∀ g ∈ generated (nextCode S x N) N,
      MulAut.conj x.val g ∈ generated (nextCode S x N) N := by
  let U := generated (nextCode S x N) N
  change U ≤ U.comap (MulAut.conj x.val).toMonoidHom
  apply sup_le
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨y,hy,rfl⟩
    change MulAut.conj x.val y.val ∈ U
    rw [conj_eq_commutatorElement_mul]
    exact U.mul_mem (hy.1.step.mem hS hx) (hy.1.mem hS hx)
  · intro g hg
    change x.val * g * x.val⁻¹ ∈ U
    exact lower_le_generated (nextCode S x N) N
      (Subgroup.Normal.conj_mem (inferInstance : (lowerCentral (FreeGroup α) N).Normal)
        g hg x.val)

theorem Code.collect (hS : Code S N) (hx : First S x) {g : FreeGroup α}
    (hg : g ∈ generated S N) :
    ∃ (k : ℤ) (y : FreeGroup α), y ∈ generated (nextCode S x N) N ∧ g = x.val ^ k * y := by
  refine Magnus.collect (lower_le_generated (nextCode S x N) N) (hS.stable hx) ?_
  suffices generated S N ≤ Subgroup.closure ({x.val} : Set (FreeGroup α)) ⊔
      generated (nextCode S x N) N from this hg
  refine sup_le ((Subgroup.closure_le _).mpr ?_) ((lower_le_generated _ _).trans le_sup_right)
  rintro _ ⟨y,hy,rfl⟩
  rcases eq_or_ne y x with rfl | hn
  · exact Subgroup.mem_sup_left (Subgroup.mem_closure_singleton_self _)
  · exact Subgroup.mem_sup_right ((Derived.base y hy hn).mem hS hx)

variable [Finite α]

omit [LinearOrder α] in
theorem finite_hull (S : Set (Entry α)) (N : ℕ) : (hull S N).Finite := by
  let F : (Σ i : Fin (N+1), Fin i.val → α) → List α := fun a => List.ofFn a.2
  apply (Set.finite_range F).subset
  intro w hw
  exact ⟨⟨⟨w.length,Nat.lt_succ_of_le hw.1⟩,w.get⟩,List.ofFn_get w⟩

theorem Code.exists_first (hS : Code S N) (hs : S.Nonempty) : ∃ x, First S x := by
  classical
  have hf : (Entry.word '' S).Finite := by
    apply (finite_hull S N).subset
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨hS.bound _ ha,a,ha,List.prefix_rfl⟩
  have hn : hf.toFinset.Nonempty := by
    obtain ⟨a,ha⟩ := hs
    exact ⟨a.word,hf.mem_toFinset.mpr ⟨a,ha,rfl⟩⟩
  obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image _ id hn
  obtain ⟨x,hx,rfl⟩ := hf.mem_toFinset.mp hw
  exact ⟨x,hx,fun y hy => hmin y.word (hf.mem_toFinset.mpr ⟨y,hy,rfl⟩)⟩

theorem Code.decrease (hS : Code S N) (hx : First S x) :
    (hull (nextCode S x N) N).ncard < (hull S N).ncard :=
  Set.ncard_lt_ncard (hS.hull_ssubset hx) (finite_hull S N)

end Parafree.Magnus
