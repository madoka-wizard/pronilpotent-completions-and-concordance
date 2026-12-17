module

public import Parafree.IntegralStep
import Lean.Elab.Tactic.Omega

/-!
# Integrality along a finite string of rational layers
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

namespace System

variable (P : System T M) {i j m : ℕ} {x y : M.D}

noncomputable def bundle (i : ℕ) : ℕ → Coeff M.act (T.N i)
  | 0 => M.base P.prime _
  | n+1 => P.next i (bundle (i+1) n)

noncomputable abbrev ring (i n : ℕ) : Subring M.D := (P.bundle i n).ring

theorem mem_base : x ∈ P.ring i 0 ↔ Terms M.act (T.N i) x := by
  rw [ring,bundle]
  exact M.on_iff P.prime _

theorem mem_next {n : ℕ} : x ∈ P.ring i (n+1) ↔ P.Test i (P.bundle (i+1) n) x := by
  rw [ring,bundle];rfl

theorem ring_le (i n : ℕ) : P.ring i n ≤ (hull M.act (T.N i)).toSubring :=
  (P.bundle i n).le

theorem ring_act (n : ℕ) {g : G} (hg : g ∈ T.N i) : M.act g ∈ P.ring i n :=
  (P.bundle _ _).group hg

theorem ring_terms (n : ℕ) {S : Set G} (hx : Terms M.act S x) (h : S ⊆ T.N i) :
    x ∈ P.ring i n := hx.into (fun _ hg => P.ring_act n (h hg))

theorem succ (i n : ℕ) : P.ring i n ≤ P.ring i (n+1) := by
  induction n generalizing i with
  | zero =>
    intro x hx
    exact P.ring_terms _ (P.mem_base.mp hx) (Set.Subset.refl _)
  | succ n ih =>
    intro x hx
    exact P.mem_next.mpr (Test.raise (ih (i+1)) (P.mem_next.mp hx))

theorem mono (i : ℕ) : Monotone (P.ring i) := monotone_nat_of_le_succ (P.succ i)

theorem simultaneous {I : Type*} [Finite I] (i : ℕ) (f : I → M.D)
    (h : ∀ t, ∃ n, f t ∈ P.ring i n) : ∃ n, ∀ t, f t ∈ P.ring i n := by
  choose n hn using h
  obtain ⟨k,hk⟩ := (Set.finite_range n).bddAbove
  exact ⟨k,fun t => P.mono i (hk (Set.mem_range_self t)) (hn t)⟩

end System

end Parafree.Fractions
