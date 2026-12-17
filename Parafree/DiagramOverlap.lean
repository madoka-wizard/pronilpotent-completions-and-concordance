module

public import Parafree.DiagramInitial
public import Parafree.DiagramForest
import Lean.Elab.Tactic.Omega

/-!
# Two equally labelled edges starting at the same vertex
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable [IsFreeGroup G] {U V W : Subgroup G} {P : Finset G} {n : ℕ}

namespace Diagram

variable {A : Finset ℕ} {E : Finset (Edge G)} {e b : Edge G} {w : ℕ → G}


open scoped Classical

variable {s : Bool}

omit [IsFreeGroup G] in
theorem key_same {a b : Node G} {C : Node G → Prop}
    (h : key U a = key U b) (hC : ∀ x, C (.inl x)) : C a ↔ C b := by
  cases a <;> cases b
  · exact iff_of_true (hC _) (hC _)
  · cases h
  · cases h
  rw [Sum.inr.inj h]

omit [IsFreeGroup G] in
theorem key_apply {a b : Node G} {f : Node G → Node G}
    (h : key U a = key U b) (hf : ∀ g, f (.inl g) = .inl g) :
    key U (f a) = key U (f b) := by
  cases a <;> cases b
  · rw [hf,hf];exact h
  · cases h
  · cases h
  rw [Sum.inr.inj h]

structure Conflict (U : Subgroup G) (P : Finset G) (E : Finset (Edge G))
    (e b : Edge G) (s : Bool) : Prop where
  mem : e ∈ E
  other : b ∈ E ∨ b.internal P
  diff : e ≠ b
  label : e.tag = b.tag
  start : key U (e.pt s) = key U (b.pt s)

namespace Conflict

variable (h : Conflict U P E e b s)
include h

theorem swap (hb : b ∈ E) : Conflict U P E b e s :=
  ⟨hb,Or.inl h.mem,h.diff.symm,h.label.symm,h.start.symm⟩

theorem target (hf : Frame P A E) : ok P A (b.pt (!s)) := by
  rcases h.other with hb|hb
  · exact hf.ends _ hb _
  obtain ⟨a,ha,he⟩ := hb.endpoints (!s)
  rw [he];exact ha

theorem read_second (hw : InGroup V (E.erase e) w) : Edge.read w b s ∈ V := by
  rw [Edge.read_mem]
  rcases h.other with hb|hb
  · exact hw _ (Finset.mem_erase.mpr ⟨h.diff.symm,hb⟩)
  rw [hb.value];exact V.one_mem

theorem terminal_diff (hUV : U ≤ V) (hw : InGroup V E w) :
    pos w (e.pt (!s)) * (pos w (b.pt (!s)))⁻¹ ∈ V := by
  have ha := hUV (key_pos w h.start)
  have he := (Edge.read_mem w e s).mpr (hw _ h.mem)
  have hb := h.read_second (w := w) (V := V)
    (fun f hf => hw f (Finset.mem_of_mem_erase hf))
  have hs : e.symbol s = b.symbol s := by rw [Edge.symbol,Edge.symbol,h.label]
  rw [Edge.read,hs] at he
  rw [Edge.read] at hb
  simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using
    V.mul_mem (V.inv_mem he) (V.mul_mem ha hb)

theorem restore (hUV : U ≤ V) (hw : InGroup V (E.erase e) w)
    (hd : pos w (e.pt (!s)) * (pos w (b.pt (!s)))⁻¹ ∈ V) : InGroup V E w := by
  intro i hi
  by_cases h' : i = e
  · subst i
    have hs : e.symbol s = b.symbol s := by rw [Edge.symbol,Edge.symbol,h.label]
    rw [← Edge.read_mem w e s,Edge.read,hs]
    exact replace_ends (h.read_second hw) (hUV (key_pos w h.start)) hd
  exact hw _ (Finset.mem_erase.mpr ⟨h',hi⟩)

theorem restore_conn (C : Node G → Prop) (hp : ∀ x, C (.inl x))
    (hc : ∀ i ∈ E.erase e, C (i.pt true) ↔ C (i.pt false))
    (ht : C (e.pt (!s)) ↔ C (b.pt (!s))) :
    ∀ i ∈ E, C (i.pt true) ↔ C (i.pt false) := by
  have hb : C (b.pt true) ↔ C (b.pt false) := by
    rcases h.other with h'|h'
    · exact hc _ (Finset.mem_erase.mpr ⟨h.diff.symm,h'⟩)
    obtain ⟨a,_,d,_,h₁,h₂,_⟩ := h'
    rw [h₁,h₂];exact iff_of_true (hp _) (hp _)
  intro i hi
  by_cases h' : i = e
  · subst i
    have he := (key_same h.start hp).trans ((connected_iff hb s).trans ht.symm)
    cases s
    · exact he.symm
    exact he
  exact hc _ (Finset.mem_erase.mpr ⟨h',hi⟩)

end Conflict

end Diagram

end Parafree.Coherence
