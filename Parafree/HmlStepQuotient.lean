module

public import Parafree.HmlIndStep
public import Parafree.HmlIntegralTransfer
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Approximation by finitely generated subgroups at a limit stage
-/

noncomputable section

namespace Parafree.Pro.Integral

open Fractions Relative Translate Induce Frame
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {e : G →* P α} {M : Model G 2}
  {H A C : Subgroup G} {X S : Set G} {n : ℕ} {b : Fin n → G}

structure Piece (M : Model G 2) (X : Set G) (H C : Subgroup G) : Prop where
  le : C ≤ H
  fg : C.FG
  determines : Determines M X C

def Locally (M : Model G 2) (X : Set G) (H : Subgroup G) : Prop :=
  ∀ x ∈ H, ∃ C, Piece M X H C ∧ x ∈ C

theorem Piece.sup (h : Piece M X H C) (k : Piece M X H A) : Piece M X H (C ⊔ A) :=
  ⟨sup_le h.le k.le,h.fg.sup k.fg,h.determines.sup k.determines⟩

theorem Piece.basis (M : Model G 2) (h : S.Finite) (i : S ⊆ X) (j : S ⊆ H) :
    Piece M X H (Subgroup.closure S) :=
  ⟨(Subgroup.closure_le _).mpr j,(Subgroup.fg_iff _).mpr ⟨_,rfl,h⟩,
    (Frame.closure M S).mono i⟩

theorem local_of_generators {Y : Set G} (h : ∀ x ∈ Y, ∃ C,
    Piece M X (Subgroup.closure Y) C ∧ x ∈ C) : Locally M X (Subgroup.closure Y) := by
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one =>
    refine ⟨_,Piece.basis M (S := ∅) Set.finite_empty (Set.empty_subset _) (Set.empty_subset _),
      Subgroup.one_mem _⟩
  | mul x y _ _ ih ik =>
    obtain ⟨C,hC,hx⟩ := ih
    obtain ⟨A,hA,hy⟩ := ik
    exact ⟨_,hC.sup hA,Subgroup.mul_mem_sup hx hy⟩
  | inv x _ ih =>
    obtain ⟨C,hC,hx⟩ := ih
    exact ⟨_,hC,C.inv_mem hx⟩

abbrev Stages (M : Model G 2) (X S : Set G) (H : Subgroup G) :=
  {C : Subgroup G // Piece M X H C ∧ S ⊆ C}

theorem Locally.cover (h : Locally M X H) (hS : S.Finite) (i : S ⊆ X) (j : S ⊆ H)
    (x : G) (hx : x ∈ H) : ∃ t : Stages M X S H, x ∈ t.val := by
  obtain ⟨C,hC,hx⟩ := h x hx
  let L := Subgroup.closure S
  have i₁ : C ≤ C ⊔ L := le_sup_left
  have i₂ : L ≤ C ⊔ L := le_sup_right
  exact ⟨⟨_,hC.sup (Piece.basis M hS i j),fun _ hy => i₂ (Subgroup.subset_closure hy)⟩,i₁ hx⟩

end Parafree.Pro.Integral

end

/-!
## Stabilization of the ordinary and integral kernels at a successor step
-/

noncomputable section

namespace Parafree.Pro.Integral

open Fractions Relative Translate Induce Frame
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {e : G →* P α} {M : Model G 2}
  {H A C : Subgroup G} {X S : Set G} {n : ℕ} {b : Fin n → G}

theorem stages_directed (M : Model G 2) (X S : Set G) (H : Subgroup G) :
    Directed (· ≤ ·) (fun t : Stages M X S H => t.val) := by
  intro u v
  have i : u.val ≤ u.val ⊔ v.val := le_sup_left
  exact ⟨⟨_,u.property.1.sup v.property.1,fun _ hx => i (u.property.2 hx)⟩,i,le_sup_right⟩

theorem Locally.approx {k : Type} [CommRing k] (h : Locally M X H)
    (hS : S.Finite) (i : S ⊆ X) (j : S ⊆ H)
    {x : k[G]} (hx : x ∈ ideal k H) : ∃ t : Stages M X S H, x ∈ ideal k t.val := by
  induction hx using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨g,hg,rfl⟩ := hv
    obtain ⟨t,ht⟩ := h.cover hS i j _ hg
    exact ⟨t,mem_ideal k ht⟩
  | zero =>
    exact ⟨⟨_,Piece.basis M hS i j,Subgroup.subset_closure⟩,Submodule.zero_mem _⟩
  | add v w _ _ ih ik =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := ik
    obtain ⟨t,i₁,i₂⟩ := stages_directed M X S H u v
    exact ⟨t,Submodule.add_mem _ (ideal_le k i₁ hu) (ideal_le k i₂ hv)⟩
  | smul r v _ ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨t,Submodule.smul_mem _ r ht⟩

theorem stable (h : Compatible e M) (hX : BasisOn M X)
    (hc : Locally M X H) (hS : S.Finite) (i : S ⊆ X) (j : S ⊆ H)
    (hb : Determines M S (Subgroup.closure (Set.range b))) :
    ∃ t : Stages M X S H, J (ZMod 2) H b = J (ZMod 2) t.val b ∧
      J ℤ H b = J ℤ t.val b := by
  let I := Stages M X S H
  let _ : Nonempty I := ⟨⟨_,Piece.basis M hS i j,Subgroup.subset_closure⟩⟩
  let U (t : I) := J (ZMod 2) t.val b
  have hd : Directed (· ≤ ·) U := by
    intro u v
    obtain ⟨t,i₁,i₂⟩ := stages_directed M X S H u v
    exact ⟨t,J_mono _ _ i₁,J_mono _ _ i₂⟩
  have hf (t : I) := finite_step h hX hb t.property.1.fg t.property.1.determines t.property.2
  obtain ⟨t,ht⟩ := h.lemma41 U hd (fun t => (hf t).1 _) (fun t => (hf t).2)
  have he : J (ZMod 2) H b ≤ U t := by
    intro x hx
    obtain ⟨u,hu⟩ := hc.approx hS i j (mem_J.mp hx)
    exact ht u (mem_J.mpr hu)
  exact ⟨t,le_antisymm he (J_mono _ _ t.property.1.le),transfer_J t.property.1.le he⟩

theorem integral_step (h : Compatible e M) (hX : BasisOn M X)
    (hc : Locally M X H) (hS : S.Finite) (i : S ⊆ X) (j : S ⊆ H)
    (hb : Determines M S (Subgroup.closure (Set.range b))) :
    Module.Projective ℤ[G] (J ℤ H b) := by
  obtain ⟨t,_,he⟩ := stable h hX hc hS i j hb
  rw [he]
  exact (finite_step h hX hb t.property.1.fg t.property.1.determines t.property.2).1 _

end Parafree.Pro.Integral

end

/-!
## The integral dimension bound (11) for adjoining one finite block
-/

noncomputable section

namespace Parafree.Pro.Integral

open Fractions Relative Translate Induce Frame
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {e : G →* P α} {M : Model G 2}
  {H A C : Subgroup G} {X S : Set G} {n : ℕ} {b : Fin n → G}

variable {k : Type} [CommRing k]

theorem present_step (k : Type) [CommRing k] (H : Subgroup G) (b : Fin n → G) :
    ∃ f : Row k G n →ₗ[k[G]] relImage k H (H ⊔ Subgroup.closure (Set.range b)),
      Function.Surjective f ∧ f.ker = J k H b := by
  let A := H ⊔ Subgroup.closure (Set.range b)
  let t := (ideal k H).mkQ.comp (weight k b)
  have he : ideal k A = ideal k H ⊔ (weight k b).range := by rw [weight_range,← ideal_sup]
  have hm (x : Row k G n) : t x ∈ relImage k H A := by
    refine Submodule.mem_map.mpr ⟨weight k b x,?_,rfl⟩
    rw [he]
    exact (show (weight k b).range ≤ _ from le_sup_right) ⟨x,rfl⟩
  let f := t.codRestrict _ hm
  refine ⟨f,?_,?_⟩
  · intro y
    obtain ⟨z,hz,he'⟩ := Submodule.mem_map.mp y.property
    change z ∈ ideal k A at hz
    rw [he] at hz
    obtain ⟨r,hr,_,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
    refine ⟨x,Subtype.ext ?_⟩
    rw [← he',map_add,show (ideal k H).mkQ r = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr hr,zero_add]
    rfl
  ext x
  rw [LinearMap.mem_ker,mem_J]
  exact ⟨fun h => (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val h),
    fun h => Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr h)⟩

theorem formula11 (h : Compatible e M) (hX : BasisOn M X)
    (hc : Locally M X H) (hS : S.Finite) (i : S ⊆ X) (j : S ⊆ H)
    (hb : Determines M S (Subgroup.closure (Set.range b))) :
    CategoryTheory.HasProjectiveDimensionLT (Bounds.asRep ℤ G
      (relImage ℤ H (H ⊔ Subgroup.closure (Set.range b)))) 2 := by
  obtain ⟨f,hf,he⟩ := present_step ℤ H b
  apply (Dimension.projective_to_dimension _ hf inferInstance).mp
  rw [he]
  exact integral_step h hX hc hS i j hb

end Parafree.Pro.Integral

end
