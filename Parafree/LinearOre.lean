module

public import Parafree.FiniteGrowth
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Push
import Lean.Elab.Tactic.Omega

/-!
# Ore dependence by a finite-dimensional support estimate
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

open Submodule Module

variable {G : Type u} [Group G] {K : Type v} [DivisionRing K]
  {R : Type w} [Ring R] [Module K R] [IsScalarTower K R R]


variable (K) (e : G → R)

noncomputable def piece (S : Finset G) : Submodule K R :=
  span K (Set.range fun x : S => e x.val)

omit [Group G] [IsScalarTower K R R] in
theorem mem_piece {S : Finset G} {x : G} (hx : x ∈ S) : e x ∈ piece K e S :=
  subset_span ⟨⟨x,hx⟩,rfl⟩

omit [Group G] [IsScalarTower K R R] in
theorem piece_le (S : Finset G) : piece K e S ≤ span K (Set.range e) :=
  span_mono (by rintro _ ⟨x,rfl⟩;exact ⟨_,rfl⟩)

omit [Group G] [IsScalarTower K R R] in
theorem exists_piece {x : R} (hx : x ∈ span K (Set.range e)) :
    ∃ S : Finset G, x ∈ piece K e S := by
  classical
  have hm (F E : Finset G) (h : F ⊆ E) : piece K e F ≤ piece K e E :=
    span_le.mpr (by rintro _ ⟨g,rfl⟩;exact mem_piece K e (h g.property))
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact ⟨{g},mem_piece K e (Finset.mem_singleton_self _)⟩
  | zero => exact ⟨∅,zero_mem _⟩
  | add x y _ _ ih ih' =>
    obtain ⟨S,hs⟩ := ih
    obtain ⟨E,he⟩ := ih'
    exact ⟨S ∪ E,add_mem (hm _ _ Finset.subset_union_left hs)
      (hm _ _ Finset.subset_union_right he)⟩
  | smul a x _ ih =>
    obtain ⟨S,hs⟩ := ih
    exact ⟨S,Submodule.smul_mem _ a hs⟩

/-- Left scalar coefficients can be moved through the basis element, possibly
changing them. This includes both ordinary and crossed group algebras. -/
def Graded : Prop :=
  ∀ (x y : G) (k : K), ∃ l : K, e x * (k • e y) = l • e (x*y)

theorem piece_mul (hc : Graded K e) {F S E : Finset G}
    (h : ∀ x ∈ F, ∀ y ∈ S, x*y ∈ E) {a b : R}
    (ha : a ∈ piece K e F) (hb : b ∈ piece K e S) : a*b ∈ piece K e E := by
  have hx (x : F) (k : K) : e x * (k • b) ∈ piece K e E := by
    unfold piece at hb
    induction hb using Submodule.span_induction generalizing k with
    | mem y hy =>
      obtain ⟨y,rfl⟩ := hy
      obtain ⟨l,hl⟩ := hc x y k
      rw [hl]
      exact Submodule.smul_mem _ l (mem_piece K e (h _ x.property _ y.property))
    | zero => simp
    | add z w _ _ ih ih' =>
      rw [smul_add,mul_add]
      exact add_mem (ih k) (ih' k)
    | smul t z _ ih =>
      rw [smul_smul]
      exact ih _
  unfold piece at ha
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,rfl⟩ := hy
    simpa using hx x 1
  | zero => simp
  | add z w _ _ ih ih' => rw [add_mul]; exact add_mem ih ih'
  | smul t z _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ t ih

theorem common_left [NoZeroDivisors R] (hg : SmallGrowth G) (hc : Graded K e)
    (hi : LinearIndependent K e) {a b : R}
    (ha : a ∈ span K (Set.range e)) (hb : b ∈ span K (Set.range e)) (hb' : b ≠ 0) :
    ∃ x ∈ span K (Set.range e), x ≠ 0 ∧ ∃ y ∈ span K (Set.range e), x*a = y*b := by
  classical
  obtain ⟨S,hs⟩ := exists_piece K e ha
  obtain ⟨T,ht⟩ := exists_piece K e hb
  obtain ⟨F,E,hlt,he⟩ := hg (S ∪ T)
  let A := piece K e F
  let B := piece K e E
  let f : (A × A) →ₗ[K] B :=
    { toFun := fun x => ⟨x.1.val*a - x.2.val*b,sub_mem
        (piece_mul K e hc (fun g hg t ht => he g hg t (Finset.mem_union_left _ ht))
          x.1.property hs)
        (piece_mul K e hc (fun g hg t ht => he g hg t (Finset.mem_union_right _ ht))
          x.2.property ht)⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change (x.1.val+y.1.val)*a - (x.2.val+y.2.val)*b = _
        rw [add_mul,add_mul,add_sub_add_comm]
        rfl
      map_smul' := by
        intro k x
        apply Subtype.ext
        change (k • x.1.val)*a - (k • x.2.val)*b = k • (x.1.val*a - x.2.val*b)
        rw [smul_mul_assoc,smul_mul_assoc,smul_sub] }
  have hA : Module.Finite K A := Module.Finite.span_of_finite K (Set.finite_range _)
  have hB : Module.Finite K B := Module.Finite.span_of_finite K (Set.finite_range _)
  have hdim : finrank K A = F.card := by
    exact (finrank_span_eq_card (hi.comp (fun i : F => i.val) Subtype.val_injective)).trans
      (Fintype.card_coe _)
  have hdim' : finrank K B ≤ E.card := by
    exact (finrank_range_le_card (R := K) (fun x : E => e x.val)).trans_eq (Fintype.card_coe _)
  have hn : ¬ Function.Injective f := by
    intro hinj
    have hu := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_prod,hdim] at hu
    omega
  have hn' : ¬ ∀ x, f x = 0 → x = 0 := by
    intro hh
    apply hn
    intro x y heq
    exact sub_eq_zero.mp (hh _ (by rw [map_sub,heq,sub_self]))
  push Not at hn'
  obtain ⟨⟨x,y⟩,heq,hne⟩ := hn'
  have he' : x.val*a = y.val*b := sub_eq_zero.mp (congrArg Subtype.val heq)
  refine ⟨x.val,piece_le K e F x.property,?_,y.val,piece_le K e F y.property,he'⟩
  intro hx
  rw [hx,zero_mul,eq_comm] at he'
  have hy := (mul_eq_zero.mp he').resolve_right hb'
  exact hne (Prod.ext (Subtype.ext hx) (Subtype.ext hy))

end Parafree.Fractions
