module

public import Parafree.HmlDense
import Lean.Elab.Tactic.Omega

/-!
# A directed family of finitely generated subgroups of the completion
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Acyclic

variable {α : Type} {H L : Subgroup (P α)}

abbrev base (α : Type) := unit (FreeGroup α)

def restrict (h : ∀ a, base α a ∈ H) : FreeGroup α →* H :=
  (base α).codRestrict H h

structure Good (H : Subgroup (P α)) : Prop where
  fg : H.FG
  contains : ∀ a, base α a ∈ H
  full : Full (restrict contains)

theorem initial [Finite α] : Good (base α).range := by
  refine ⟨(Group.fg_iff_subgroup_fg _).mp inferInstance,fun a => ⟨a,rfl⟩,?_⟩
  intro x
  obtain ⟨a,ha⟩ := x.property
  exact ⟨a,congrArg Abelianization.of (Subtype.ext ha)⟩

/-- The subgroup of elements whose classes in the abelianization of H
are represented by the original letters. -/
def generated (h : ∀ a, base α a ∈ H) : Subgroup (P α) :=
  (((Abelianization.of.comp (restrict h)).range).comap Abelianization.of).map H.subtype

theorem mem_generated {h : ∀ a, base α a ∈ H} {x : H} :
    x.val ∈ generated h ↔ ∃ a, Abelianization.of (restrict h a) = Abelianization.of x := by
  constructor
  · rintro ⟨y,hy,he⟩
    obtain rfl : y = x := Subtype.ext he
    exact hy
  · exact fun hx => ⟨x,hx,rfl⟩

theorem Good.le_generated (h : Good H) (i : H ≤ L) (hL : ∀ a, base α a ∈ L) :
    H ≤ generated hL := by
  intro x hx
  let t := Subgroup.inclusion i
  obtain ⟨a,ha⟩ := h.full ⟨x,hx⟩
  apply (mem_generated (x := t ⟨x,hx⟩)).mpr
  exact ⟨a,congrArg (Abelianization.map t) ha⟩

theorem Good.of_generated (hf : H.FG) (h : ∀ a, base α a ∈ H) (hg : H ≤ generated h) :
    Good H := ⟨hf,h,fun x => mem_generated.mp (hg x.property)⟩

theorem Good.sup (h : Good H) (k : Good L) : Good (H ⊔ L) := by
  have hc : ∀ a, base α a ∈ H ⊔ L := fun a => Subgroup.mem_sup_left (h.contains a)
  exact Good.of_generated (h.fg.sup k.fg) hc
    (sup_le (h.le_generated le_sup_left hc) (k.le_generated le_sup_right hc))

theorem Good.adjoin {C I : Type} [Finite I] (h : Good H) (c : C → H)
    {w : I → Word C I} (hw : Balanced w) {x : I → P α}
    (hx : Solves (H.subtype ∘ c) w x) :
    Good (H ⊔ Subgroup.closure (Set.range x)) := by
  let M := H ⊔ Subgroup.closure (Set.range x)
  have hc : ∀ a, base α a ∈ M := fun a => Subgroup.mem_sup_left (h.contains a)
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

variable (α) [Finite α]

def core : Subgroup (P α) where
  carrier := {x | ∃ H, Good H ∧ x ∈ H}
  one_mem' := ⟨_,initial,(base α).range.one_mem⟩
  inv_mem' := by
    rintro x ⟨H,h,hx⟩
    exact ⟨H,h,H.inv_mem hx⟩
  mul_mem' := by
    rintro x y ⟨H,h,hx⟩ ⟨L,k,hy⟩
    exact ⟨_,h.sup k,(H ⊔ L).mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hy)⟩

variable {α}

theorem Good.le_core (h : Good H) : H ≤ core α := fun _ hx => ⟨_,h,hx⟩

def Good.into (h : Good H) : H →* core α := Subgroup.inclusion h.le_core

def inclusion (α : Type) [Finite α] : FreeGroup α →* core α :=
  restrict (fun a => initial.le_core (initial.contains a))

theorem finite_stage (S : Finset (core α)) :
    ∃ H : Subgroup (P α), Good H ∧ ∀ x ∈ S, (x : P α) ∈ H := by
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

end Parafree.Pro.Homology.Acyclic
