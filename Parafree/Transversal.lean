module

public import Parafree.Filling
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Rewriting across a finite extension

Use left coset representatives, read words from the right, and normalize
the representative of the distinguished coset to the identity.
-/

@[expose] public section

noncomputable section

namespace Parafree.Dehn

universe u v

variable {G : Type u} [Group G] {α : Type v}

namespace Extension

variable (H : Subgroup G)

abbrev Alphabet (H : Subgroup G) (α : Type v) := α ⊕ (G ⧸ H)

abbrev Input (H : Subgroup G) (α : Type v) := (Alphabet H α × Bool) × (G ⧸ H)

def start : G ⧸ H := QuotientGroup.mk (1 : G)

def repr (q : G ⧸ H) : G := by
  classical
  exact if q = start H then 1 else q.out

@[simp] theorem repr_start : repr H (start H) = 1 := by
  classical
  rw [repr, if_pos rfl]

@[simp] theorem mk_repr (q : G ⧸ H) : (QuotientGroup.mk (repr H q) : G ⧸ H) = q := by
  classical
  by_cases h : q = start H
  · rw [h, repr_start]; rfl
  · rw [repr, if_neg h, QuotientGroup.out_eq']

def embed : FreeGroup α →* FreeGroup (Alphabet H α) :=
  FreeGroup.lift (fun a => FreeGroup.of (Sum.inl a))

def mark (q : G ⧸ H) : FreeGroup (Alphabet H α) := FreeGroup.of (Sum.inr q)

variable {H} (P : Presentation H α)

def eval : FreeGroup (Alphabet H α) →* G :=
  FreeGroup.lift (Sum.elim (fun a => (P.eval (FreeGroup.of a)).val) (repr H))

@[simp] theorem eval_mark (q : G ⧸ H) : eval P (mark H q) = repr H q := by
  rw [mark, eval, FreeGroup.lift_apply_of]
  rfl

@[simp] theorem eval_embed (x : FreeGroup α) : eval P (embed H x) = (P.eval x).val := by
  have he : (eval P).comp (embed H) = H.subtype.comp P.eval := by
    apply FreeGroup.ext_hom
    intro a
    rw [MonoidHom.comp_apply, embed, FreeGroup.lift_apply_of, eval, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun he x

theorem decompose (x : G) : ∃ w : FreeGroup α,
    x = repr H (QuotientGroup.mk x) * (P.eval w).val := by
  let r := repr H (QuotientGroup.mk x)
  let y : H := ⟨r⁻¹ * x, QuotientGroup.eq.mp (mk_repr H (QuotientGroup.mk x))⟩
  obtain ⟨w, hw⟩ := P.onto y
  exact ⟨w, by rw [hw]; exact (mul_inv_cancel_left r x).symm⟩

theorem eval_onto : Function.Surjective (eval P) := by
  intro x
  obtain ⟨w,hw⟩ := decompose P x
  refine ⟨mark H (QuotientGroup.mk x) * embed H w, ?_⟩
  rw [map_mul, eval_mark, eval_embed]
  exact hw.symm

def stepValue (i : Input H α) : G := eval P (letter i.1) * repr H i.2

def next (i : Input H α) : G ⧸ H := QuotientGroup.mk (stepValue P i)

def back (i : Input H α) := Classical.choose (decompose P (stepValue P i))

theorem back_spec (i : Input H α) :
    eval P (letter i.1) * repr H i.2 =
      repr H (next P i) * (P.eval (back P i)).val :=
  Classical.choose_spec (decompose P (stepValue P i))

theorem back_bounded [H.FiniteIndex] [Finite α] :
    ∃ B : ℕ, ∀ i, ∃ d ≤ B, Spells (back P i) d := by
  choose len hlen using fun i => exists_spelling (back P i)
  obtain ⟨B,hB⟩ := (Set.finite_range len).bddAbove
  exact ⟨B,fun i => ⟨len i,hB (Set.mem_range_self i),hlen i⟩⟩

def rule (i : Input H α) :=
  (letter i.1 * mark H i.2) * (mark H (next P i) * embed H (back P i))⁻¹

def rels : Set (FreeGroup (Alphabet H α)) :=
  embed H '' P.rels ∪ Set.range (rule P) ∪ {mark H (start H)}

theorem finite [H.FiniteIndex] [Finite α] : (rels P).Finite :=
  ((P.finite.image _).union (Set.finite_range _)).union (Set.finite_singleton _)

theorem valid : rels P ⊆ ((eval P).ker : Set (FreeGroup (Alphabet H α))) := by
  rintro _ ((⟨w,hw,rfl⟩ | ⟨i,rfl⟩) | h)
  · apply MonoidHom.mem_ker.mpr
    rw [eval_embed, MonoidHom.mem_ker.mp (P.valid hw)]
    rfl
  · apply MonoidHom.mem_ker.mpr
    rw [rule, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, eval_mark, eval_mark,
      eval_embed, back_spec]
  · rw [Set.mem_singleton_iff] at h
    rw [h, SetLike.mem_coe, MonoidHom.mem_ker, eval_mark, repr_start]

end Extension

end Parafree.Dehn
