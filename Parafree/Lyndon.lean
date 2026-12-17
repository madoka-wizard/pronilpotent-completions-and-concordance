module

public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Infix
import Lean.Elab.Tactic.Omega

/-!
# Lexicographic order and Lyndon words
-/

@[expose] public section

namespace Parafree.Magnus

universe u

variable {α : Type u} [LinearOrder α] {a b c d : List α}

theorem left_lex (c : List α) (h : a < b) : c ++ a < c ++ b := by
  induction c with
  | nil => exact h
  | cons _ _ ih => exact List.Lex.cons ih

theorem lex_extend (h : a < b) (hn : ¬ a <+: b) (c d : List α) :
    a ++ c < b ++ d := by
  induction a generalizing b with
  | nil => exact False.elim (hn List.nil_prefix)
  | cons i a ih =>
    cases b with
    | nil => cases h
    | cons j b =>
      rcases List.cons_lt_cons_iff.mp h with hlt | ⟨rfl,hab⟩
      · exact List.Lex.rel hlt
      · exact List.Lex.cons (ih hab (fun hp => hn (List.cons_prefix_cons.mpr ⟨rfl,hp⟩)))

theorem lex_extend_equal (h : a < b) (he : a.length = b.length) (c d : List α) :
    a ++ c < b ++ d := by
  apply lex_extend h
  rintro ⟨u, rfl⟩
  rw [List.length_append] at he
  have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
  simp [hu] at h

theorem lex_append_le (a b : List α) : a ≤ a ++ b := by
  cases b with
  | nil => simp
  | cons i b => simpa using (left_lex a (show [] < i :: b from List.Lex.nil)).le

theorem lex_append_mono (hab : a ≤ b) (he : a.length = b.length) (hcd : c ≤ d) :
    a ++ c ≤ b ++ d := by
  rcases hab.lt_or_eq with h | rfl
  · exact (lex_extend_equal h he c d).le
  rcases hcd.lt_or_eq with h | rfl
  · exact (left_lex a h).le
  exact le_rfl

/-- A nonempty word strictly smaller than every nonempty proper suffix. -/
structure Lyndon (w : List α) : Prop where
  ne : w ≠ []
  suffix : ∀ a b, w = a ++ b → a ≠ [] → b ≠ [] → w < b

theorem lyndon_singleton (a : α) : Lyndon [a] := by
  refine ⟨by simp, ?_⟩
  intro u v he hu hv
  have hl := congrArg List.length he
  simp only [List.length_singleton,List.length_append] at hl
  have := List.length_pos_iff.mpr hu
  have := List.length_pos_iff.mpr hv
  omega

theorem Lyndon.join_lt (hb : Lyndon b) (hna : a ≠ []) (hlt : a < b) : a ++ b < b := by
  by_cases hp : a <+: b
  · obtain ⟨u,rfl⟩ := hp
    have hu : u ≠ [] := by rintro rfl; simp at hlt
    exact left_lex a (hb.suffix _ _ rfl hna hu)
  · simpa using lex_extend hlt hp b []

theorem Lyndon.join (ha : Lyndon a) (hb : Lyndon b) (hlt : a < b) :
    Lyndon (a ++ b) := by
  have hj := hb.join_lt ha.ne hlt
  refine ⟨by simp [ha.ne], ?_⟩
  intro u v he hu hv
  rcases List.append_eq_append_iff.mp he with ⟨t,_,ht⟩ | ⟨t,ht,rfl⟩
  · rcases eq_or_ne t [] with rfl | hn
    · simp at ht
      exact ht ▸ hj
    exact hj.trans (hb.suffix _ _ ht hn hv)
  · rcases eq_or_ne t [] with heq | hn
    · simpa [heq] using hj
    have h := ha.suffix _ _ ht hu hn
    have hnp : ¬ a <+: t := by
      intro hp
      have hl := hp.length_le
      rw [ht, List.length_append] at hl
      have := List.length_pos_iff.mpr hu
      omega
    exact lex_extend h hnp _ _

theorem Lyndon.rotate (ha : Lyndon a) (hb : Lyndon b) (hlt : a < b) :
    a ++ b < b ++ a := (hb.join_lt ha.ne hlt).trans_le (lex_append_le _ _)

end Parafree.Magnus
