module

public import Parafree.Transversal
import Lean.Elab.Tactic.Omega

/-!
# A linear area bound survives passage to finite extensions

One cell removes the distinguished coset letter. Each input letter
requires one additional rewriting cell and at most B subgroup letters.
In particular no normality assumption on the subgroup is needed.
-/

@[expose] public section

noncomputable section

namespace Parafree

universe u v

namespace Dehn.Extension

variable {G : Type u} [Group G] {H : Subgroup G} {α : Type v}
  (P : Presentation H α) {B : ℕ}

theorem mark_cell : Fills (rels P) (mark H (start H)) 1 :=
  .cell (Or.inr rfl)

theorem normalForm (hB : ∀ i, ∃ d ≤ B, Spells (back P i) d)
    {w : FreeGroup (Alphabet H α)} {n : ℕ} (hw : Spells w n) :
    ∃ (q : G ⧸ H) (a : FreeGroup α) (m : ℕ), m ≤ B*n ∧ Spells a m ∧
      Fills (rels P) (w * (mark H q * embed H a)⁻¹) (n+1) := by
  induction hw with
  | nil =>
    refine ⟨start H, 1, 0, Nat.zero_le _, .nil, ?_⟩
    rw [map_one, mul_one, one_mul]
    exact (mark_cell P).inv
  | @cons l w n hw ih =>
    obtain ⟨q,a,m,hm,ha,hf⟩ := ih
    let i : Input H α := (l,q)
    obtain ⟨d,hd,hb⟩ := hB i
    refine ⟨next P i, back P i * a, d + m, ?_, hb.mul ha, ?_⟩
    · rw [Nat.mul_succ]
      omega
    · have hcell : Fills (rels P)
          ((letter l * mark H q) * (mark H (next P i) * embed H (back P i))⁻¹) 1 :=
        .cell (Or.inl (Or.inr ⟨i,rfl⟩))
      have hR := hcell.right (embed H a)
      rw [mul_assoc (letter l), mul_assoc (mark H (next P i)), ← map_mul] at hR
      exact (hf.left (letter l)).trans hR

theorem normalForm_value {q : G ⧸ H} {a : FreeGroup α}
    {w : FreeGroup (Alphabet H α)} {n : ℕ}
    (h : Fills (rels P) (w * (mark H q * embed H a)⁻¹) n)
    (hw : eval P w = 1) : q = start H ∧ P.eval a = 1 := by
  have he := MonoidHom.mem_ker.mp (Subgroup.normalClosure_le_normal (valid P) h.mem)
  rw [map_mul, map_inv, mul_inv_eq_one, hw, map_mul, eval_mark, eval_embed] at he
  have hq : q = start H := by
    have hh := congrArg (QuotientGroup.mk : G → G ⧸ H) he
    rw [QuotientGroup.mk_mul_of_mem _ (P.eval a).property, mk_repr] at hh
    exact hh.symm
  rw [hq, repr_start, one_mul] at he
  exact ⟨hq,Subtype.ext he.symm⟩

theorem linear (hB : ∀ i, ∃ d ≤ B, Spells (back P i) d)
    (w : FreeGroup (Alphabet H α)) (n : ℕ) (hw : Spells w n) (he : eval P w = 1) :
    Fills (rels P) w ((3 + P.rate * B) * n) := by
  by_cases hn : n = 0
  · subst n
    rw [hw.zero, Nat.mul_zero]
    exact .empty
  obtain ⟨q,a,m,hm,ha,hf⟩ := normalForm P hB hw
  obtain ⟨hq,hk⟩ := normalForm_value P hf he
  subst q
  have horig := P.linear a m ha hk
  have hin : Fills (rels P) (embed H a) (P.rate * m) :=
    horig.map _ (fun r hr => Or.inl (Or.inl ⟨r, hr, rfl⟩))
  have hall := hf.mul ((mark_cell P).mul hin)
  rw [inv_mul_cancel_right] at hall
  apply hall.weaken
  rw [Nat.add_mul, Nat.mul_assoc P.rate]
  have hmul := Nat.mul_le_mul_left P.rate hm
  omega

include P in
theorem exists_presentation [H.FiniteIndex] [Finite α] :
    Nonempty (Presentation G (Alphabet H α)) := by
  obtain ⟨B,hB⟩ := back_bounded P
  exact ⟨⟨eval P, eval_onto P, rels P, finite P, valid P, 3 + P.rate * B, linear P hB⟩⟩

end Dehn.Extension

theorem WordHyperbolic.of_finiteIndex {G : Type u} [Group G]
    {H : Subgroup G} [H.FiniteIndex] (h : WordHyperbolic H) : WordHyperbolic G := by
  obtain ⟨α,ha,⟨P⟩⟩ := h
  exact ⟨Dehn.Extension.Alphabet H α,inferInstance,Dehn.Extension.exists_presentation P⟩

end Parafree
