module

public import Parafree.HmlWedgeSymbol
public import Mathlib.LinearAlgebra.Alternating.Curry
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Exterior multiplication by one element
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Pro.Homology
open scoped TensorProduct Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L] [AddCommGroup V] {n : ℕ}

def prepend (t : G) (L : Type) [AddCommGroup L] (n : ℕ) :
    ExtCoeff G L n →ₗ[ℤ] ExtCoeff G L (n+1) :=
  (exteriorPower.alternatingMapLinearEquiv
    ((exteriorPower.ιMulti ℤ (n+1)).curryLeft (Additive.ofMul t))).rTensor L

theorem prepend_atom (t : G) (v : Fin n → G) (l : L) :
    prepend t L n (wedge v ⊗ₜ[ℤ] l) = wedge (Fin.cons t v) ⊗ₜ[ℤ] l := by
  erw [prepend,LinearMap.rTensor_tmul,wedge,wedge,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,AlternatingMap.curryLeft_apply_apply]

theorem compare_prepend (t : G) (x : ExtCoeff G L n) :
    compare G L (n+1) (prepend t L n x) = rise t L n (compare G L n x) := by
  refine ext_induction (P := fun y => compare G L (n+1) (prepend t L n y) =
    rise t L n (compare G L n y)) (by simp)
    (fun _ _ h h' => by rw [map_add,map_add,map_add,map_add,h,h']) ?_ x
  intro v l
  rw [prepend_atom,compare_wedge,compare_wedge,symbol_cons]

theorem wedge_repeat (v : Fin n → G) (i j : Fin n) (h : v i = v j) (hne : i ≠ j) :
    wedge v = 0 :=
  (exteriorPower.ιMulti ℤ n).map_eq_zero_of_eq _ (congrArg Additive.ofMul h) hne

theorem wedge_swap (v : Fin n → G) (i j : Fin n) (hne : i ≠ j) :
    wedge (v ∘ Equiv.swap i j) = -wedge v :=
  (exteriorPower.ιMulti ℤ n).map_swap (Additive.ofMul ∘ v) hne

end Parafree.Adic.Bar

end

/-!
## Wedges on a spanning set for a split character
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Pro.Homology
open scoped TensorProduct Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L] [AddCommGroup V] {n : ℕ}

variable {χ : G →* Multiplicative ℤ} (s : Splitting χ)

def splittingSet : Set (Additive G) := {x | x.toMul ∈ χ.ker ∨ x.toMul = s.t}

theorem split_span : Submodule.span ℤ (splittingSet s) = ⊤ := by
  apply top_unique
  intro x _
  have hx : Additive.ofMul (s.part x.toMul).val +
      (χ x.toMul).toAdd • Additive.ofMul s.t = x :=
    congrArg Additive.ofMul (s.reconstruct x.toMul)
  have ha : Additive.ofMul (s.part x.toMul).val ∈ Submodule.span ℤ (splittingSet s) :=
    Submodule.subset_span (Or.inl (s.part x.toMul).property)
  have ht : Additive.ofMul s.t ∈ Submodule.span ℤ (splittingSet s) :=
    Submodule.subset_span (Or.inr rfl)
  exact hx ▸ Submodule.add_mem _ ha (Submodule.smul_mem _ _ ht)

theorem leading (v : Fin (n+1) → G) (hv : ∀ i, v i ∈ χ.ker ∨ v i = s.t) (h : v 0 = s.t) (l : L) :
    ∃ b : ExtCoeff χ.ker L n, prepend s.t L n (induced χ.ker.subtype L n b) = wedge v ⊗ₜ[ℤ] l := by
  by_cases hk : ∀ i : Fin n, v i.succ ∈ χ.ker
  · let w : Fin n → χ.ker := fun i => ⟨v i.succ,hk i⟩
    refine ⟨wedge w ⊗ₜ[ℤ] l,?_⟩
    rw [induced_atom,prepend_atom]
    have he : Fin.cons s.t (χ.ker.subtype ∘ w) = v := by
      change Fin.cons s.t (Fin.tail v) = v
      rw [← h,Fin.cons_self_tail]
    rw [he]
  · push Not at hk
    obtain ⟨i,hi⟩ := hk
    have hz := wedge_repeat v i.succ 0 (((hv i.succ).resolve_left hi).trans h.symm) i.succ_ne_zero
    exact ⟨0,by rw [map_zero,map_zero,hz,TensorProduct.zero_tmul]⟩

theorem contains_lift (v : Fin (n+1) → G) (hv : ∀ i, v i ∈ χ.ker ∨ v i = s.t)
    (i : Fin (n+1)) (h : v i = s.t) (l : L) :
    ∃ b : ExtCoeff χ.ker L n, prepend s.t L n (induced χ.ker.subtype L n b) = wedge v ⊗ₜ[ℤ] l := by
  by_cases hi : i = 0
  · subst i;exact leading s v hv h l
  let w := v ∘ Equiv.swap i 0
  have hw : w 0 = s.t := by simp [w,h]
  obtain ⟨b,hb⟩ := leading s w (fun j => hv _) hw l
  refine ⟨-b,?_⟩
  rw [map_neg,map_neg,hb]
  unfold w
  rw [wedge_swap v i 0 hi,TensorProduct.neg_tmul,neg_neg]

end Parafree.Adic.Bar

end

/-!
## Decomposition of exterior powers over a split integral character
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Pro.Homology
open scoped TensorProduct Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L] [AddCommGroup V] {n : ℕ}

variable {χ : G →* Multiplicative ℤ} (s : Splitting χ)

def SplitForm (x : ExtCoeff G L (n+1)) : Prop :=
  ∃ (a : ExtCoeff χ.ker L (n+1)) (b : ExtCoeff χ.ker L n),
    induced χ.ker.subtype L (n+1) a + prepend s.t L n (induced χ.ker.subtype L n b) = x

theorem split_add (x y : ExtCoeff G L (n+1)) (hx : SplitForm s x) (hy : SplitForm s y) :
    SplitForm s (x+y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  exact ⟨a+c,b+d,by rw [map_add,map_add,map_add,add_add_add_comm]⟩

theorem split_atom (v : Fin (n+1) → G) (hv : ∀ i, v i ∈ χ.ker ∨ v i = s.t) (l : L) :
    SplitForm s (wedge v ⊗ₜ[ℤ] l) := by
  by_cases hk : ∀ i, v i ∈ χ.ker
  · let w : Fin (n+1) → χ.ker := fun i => ⟨v i,hk i⟩
    refine ⟨wedge w ⊗ₜ[ℤ] l,0,?_⟩
    rw [induced_atom,map_zero,map_zero,add_zero]
    rfl
  · push Not at hk
    obtain ⟨i,hi⟩ := hk
    obtain ⟨b,hb⟩ := contains_lift s v hv i ((hv i).resolve_left hi) l
    exact ⟨0,b,by rw [map_zero,zero_add,hb]⟩

theorem split_form (x : ExtCoeff G L (n+1)) : SplitForm s x :=
  ext_span (splittingSet s) (split_span s) ⟨0,0,by simp⟩ (split_add s)
    (fun v hv => split_atom s v hv) x

theorem compare_split (a : ExtCoeff χ.ker L (n+1)) (b : ExtCoeff χ.ker L n) :
    compare G L (n+1)
      (induced χ.ker.subtype L (n+1) a + prepend s.t L n (induced χ.ker.subtype L n b)) =
        join s L n (compare χ.ker L (n+1) a, compare χ.ker L n b) := by
  rw [map_add,natural,compare_prepend,natural,join_eval]

end Parafree.Adic.Bar

end
