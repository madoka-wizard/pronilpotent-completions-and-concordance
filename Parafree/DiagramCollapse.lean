module

public import Parafree.DiagramFold
import Lean.Elab.Tactic.Omega

/-!
# Auxiliary vertices cannot be endpoints of a conflict in a minimal diagram
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable [IsFreeGroup G] {U V W : Subgroup G} {P : Finset G} {n : ℕ}

namespace Diagram

variable {A : Finset ℕ} {E : Finset (Edge G)} {e b : Edge G} {w : ℕ → G}


open scoped Classical

variable {s : Bool} {B : Finset ℕ} {f : Node G → Node G}

def collapse (j : ℕ) (u : Node G) : Node G → Node G
  | .inl a => .inl a
  | .inr i => if i = j then u else .inr i

omit [Group G] [IsFreeGroup G] in
theorem collapse_other {j : ℕ} {u : Node G} (h : u ≠ .inr j) : collapse j u u = u := by
  cases u
  · rfl
  simp_all [collapse]

omit [Group G] [IsFreeGroup G] in
theorem ok.erase {j : ℕ} {u : Node G} (h : ok P A u) (hn : u ≠ .inr j) :
    ok P (A.erase j) u := by
  cases u with
  | inl => exact h
  | inr i => exact Finset.mem_erase.mpr ⟨fun he => hn (congrArg Sum.inr he),h⟩

namespace Conflict

variable (h : Conflict U P E e b s) (p : Minimal U V P n A E)
include h p

theorem distinct : key U (e.pt (!s)) ≠ key U (b.pt (!s)) := by
  intro he
  have hp := h.drop p.toPresents le_rfl p.le he
  have hn := folded_card (f := id) h.mem
  exact (not_le_of_gt hn) (p.minimal hp (hn.le.trans p.bound))

theorem first_pin : ∃ a ∈ P, e.pt (!s) = .inl a := by
  have hc := p.ends e h.mem (!s)
  cases he : e.pt (!s) with
  | inl a =>
    rw [he] at hc
    exact ⟨a,hc,rfl⟩
  | inr j =>
    rw [he] at hc
    have hj : j ∈ A := hc
    let u := b.pt (!s)
    have hu : u ≠ .inr j := by
      intro hu
      exact h.distinct p (congrArg _ (he.trans hu.symm))
    let f := collapse j u
    have hp : Presents U V P (A.erase j) (folded E e f) := by
      refine h.fold p.toPresents le_rfl p.le (fun _ => rfl) ?_ ?_ ?_ ?_
      · intro v hv
        cases v with
        | inl => exact hv
        | inr i =>
          change ok P _ (if i = j then u else .inr i)
          split
          · exact (h.target p.toFrame).erase hu
          next hne => exact Finset.mem_erase.mpr ⟨hne,hv⟩
      · intro i hi
        obtain ⟨hn,ha⟩ := Finset.mem_erase.mp hi
        exact ⟨ha,if_neg hn⟩
      · rw [he]
        change key U (if j = j then u else .inr j) = key U (collapse j u u)
        rw [if_pos rfl,collapse_other hu]
      intro w hw i
      by_cases hij : i = j
      · subst i
        have hh := V.inv_mem (h.terminal_diff p.le hw)
        rw [he,pos,mul_inv_rev,inv_inv] at hh
        rw [show f (.inr j) = u from if_pos rfl]
        exact hh
      rw [show f (.inr i) = .inr i from if_neg hij,pos,mul_inv_cancel]
      exact V.one_mem
    have hn := folded_card (f := f) h.mem
    have hbound := p.bound
    exact False.elim ((not_le_of_gt hn) (p.minimal hp (by
      rw [Finset.card_erase_of_mem hj]
      omega)))

theorem second_pin : ∃ a ∈ P, b.pt (!s) = .inl a := by
  rcases h.other with hb|hb
  · exact (h.swap hb).first_pin p
  exact hb.endpoints _

end Conflict

end Diagram

end Parafree.Coherence
