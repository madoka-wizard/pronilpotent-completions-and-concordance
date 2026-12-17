module

public import Parafree.HmlDense
import Lean.Elab.Tactic.Omega

/-!
# Finitely generated stages over an arbitrary homomorphism
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Revised.LocalStages

open Acyclic

variable {G B : Type} [Group G] [Group B] {j : G →* B} {H L : Subgroup B}

def restrict (h : ∀ a, j a ∈ H) : G →* H :=
  (j).codRestrict H h

structure Good (j : G →* B) (H : Subgroup B) : Prop where
  fg : H.FG
  contains : ∀ a, j a ∈ H
  full : Full (restrict contains)

theorem initial [Group.FG G] : Good j j.range := by
  refine ⟨(Group.fg_iff_subgroup_fg _).mp inferInstance,fun a => ⟨a,rfl⟩,?_⟩
  intro x
  obtain ⟨a,ha⟩ := x.property
  exact ⟨a,congrArg Abelianization.of (Subtype.ext ha)⟩

/-- The subgroup of elements whose classes in the abelianization of H
are represented by the original letters. -/
def generated (h : ∀ a, j a ∈ H) : Subgroup B :=
  (((Abelianization.of.comp (restrict h)).range).comap Abelianization.of).map H.subtype

theorem mem_generated {h : ∀ a, j a ∈ H} {x : H} :
    x.val ∈ generated h ↔ ∃ a, Abelianization.of (restrict h a) = Abelianization.of x := by
  constructor
  · rintro ⟨y,hy,he⟩
    obtain rfl : y = x := Subtype.ext he
    exact hy
  · exact fun hx => ⟨x,hx,rfl⟩

theorem Good.le_generated (h : Good j H) (i : H ≤ L) (hL : ∀ a, j a ∈ L) :
    H ≤ generated hL := by
  intro x hx
  let t := Subgroup.inclusion i
  obtain ⟨a,ha⟩ := h.full ⟨x,hx⟩
  apply (mem_generated (x := t ⟨x,hx⟩)).mpr
  exact ⟨a,congrArg (Abelianization.map t) ha⟩

theorem Good.of_generated (hf : H.FG) (h : ∀ a, j a ∈ H) (hg : H ≤ generated h) :
    Good j H := ⟨hf,h,fun x => mem_generated.mp (hg x.property)⟩

theorem Good.sup (h : Good j H) (k : Good j L) : Good j (H ⊔ L) := by
  have hc : ∀ a, j a ∈ H ⊔ L := fun a => Subgroup.mem_sup_left (h.contains a)
  exact Good.of_generated (h.fg.sup k.fg) hc
    (sup_le (h.le_generated le_sup_left hc) (k.le_generated le_sup_right hc))

theorem Good.adjoin {C I : Type} [Finite I] (h : Good j H) (c : C → H)
    {w : I → Word C I} (hw : Balanced w) {x : I → B}
    (hx : Solves (H.subtype ∘ c) w x) :
    Good j (H ⊔ Subgroup.closure (Set.range x)) := by
  let M := H ⊔ Subgroup.closure (Set.range x)
  have hc : ∀ a, j a ∈ M := fun a => Subgroup.mem_sup_left (h.contains a)
  have hi : H ≤ M := le_sup_left
  have hm : (Subgroup.closure (Set.range x)).FG :=
    (Subgroup.fg_iff _).mpr ⟨_,rfl,Set.finite_range _⟩
  refine Good.of_generated (h.fg.sup hm) hc
    (sup_le (h.le_generated hi hc) ((Subgroup.closure_le _).mpr ?_))
  rintro _ ⟨i,rfl⟩
  let y : I → M := fun j => ⟨x j,Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_range_self j))⟩
  let t := Subgroup.inclusion hi
  have hy : Solves (t ∘ c) w y := by
    intro j
    apply M.subtype_injective
    rw [eval_map]
    exact hx j
  let z := evaluate c (fun _ : I => 1) (w i)
  obtain ⟨a,ha⟩ := h.full z
  apply (mem_generated (x := y i)).mpr
  refine ⟨a,?_⟩
  have he : Abelianization.of (restrict hc a) = Abelianization.of (t z) :=
    congrArg (Abelianization.map t) ha
  rw [he,hy i]
  dsimp only [z]
  rw [eval_map,eval_map,eval_map]
  exact abelian_eval _ _ _ (hw i)

variable (j) [Group.FG G]

def family : Subgroup B where
  carrier := {x | ∃ H, Good j H ∧ x ∈ H}
  one_mem' := ⟨_,initial,j.range.one_mem⟩
  inv_mem' := by
    rintro x ⟨H,h,hx⟩
    exact ⟨H,h,H.inv_mem hx⟩
  mul_mem' := by
    rintro x y ⟨H,h,hx⟩ ⟨L,k,hy⟩
    exact ⟨_,h.sup k,(H ⊔ L).mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hy)⟩

variable {j}

theorem Good.le_core (h : Good j H) : H ≤ family j := fun _ hx => ⟨_,h,hx⟩

def Good.into (h : Good j H) : H →* family j := Subgroup.inclusion h.le_core

def inclusion (j : G →* B) : G →* family j :=
  restrict (fun a => (initial (j := j)).le_core ((initial (j := j)).contains a))

theorem finite_stage (S : Finset (family j)) :
    ∃ H : Subgroup B, Good j H ∧ ∀ x ∈ S, (x : B) ∈ H := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨_,initial,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨H,h,ha⟩ := a.property
    obtain ⟨L,k,hL⟩ := ih
    refine ⟨_,h.sup k,fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Subgroup.mem_sup_left ha
    · exact Subgroup.mem_sup_right (hL _ hx)

variable {C I : Type}

theorem finite_coefficients [Finite I] (c : C → family j) (w : I → Word C I) :
    ∃ (H : Subgroup B) (_ : Good j H) (d : C → H),
      ∀ (x : I → B) i, evaluate (H.subtype ∘ d) x (w i) =
        evaluate ((family j).subtype ∘ c) x (w i) := by
  classical
  let _ := Fintype.ofFinite I
  choose S hS using fun i => finite_letters (w i)
  let t : C ⊕ I → family j := Sum.elim c (fun _ => 1)
  let U := Finset.univ.biUnion S
  obtain ⟨H,h,ht⟩ := finite_stage (U.image t)
  let d : C → H := fun a => if ha : (c a).val ∈ H then ⟨_,ha⟩ else 1
  let r : Word C I →* Word C I := FreeGroup.lift fun v =>
    if (t v).val ∈ H then FreeGroup.of v else 1
  have hr (i : I) : r (w i) = w i := by
    apply hS i r
    intro v hv
    have hu : v ∈ U := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hv⟩
    simp only [r,FreeGroup.lift_apply_of,if_pos (ht _ (Finset.mem_image_of_mem t hu))]
  refine ⟨H,h,d,fun x i => ?_⟩
  have he : evaluate (H.subtype ∘ d) x = (evaluate ((family j).subtype ∘ c) x).comp r := by
    apply FreeGroup.ext_hom
    rintro (a|j)
    · by_cases ha : (c a).val ∈ H <;> simp [r,d,t,ha]
    · simp [r,t]
  rw [he,MonoidHom.comp_apply,hr]

theorem stable [Finite I] (c : C → family j) {w : I → Word C I}
    (hw : Balanced w) {x : I → B} (hx : Solves ((family j).subtype ∘ c) w x) :
    ∀ i, x i ∈ family j := by
  obtain ⟨H,h,d,hd⟩ := finite_coefficients c w
  have he : Solves (H.subtype ∘ d) w x := fun i => (hx i).trans (hd x i).symm
  intro i
  exact (h.adjoin d hw he).le_core
    (Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_range_self i)))

end Parafree.Pro.Homology.Revised.LocalStages
