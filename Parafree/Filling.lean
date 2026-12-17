module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Lean.Elab.Tactic.Omega

/-!
# Word hyperbolicity via the linear isoperimetric inequality

`Spells w n` means that w has a spelling of length n, including
unreduced words. `Fills R w n` gives a product of at most n conjugates
of relators or their inverses. The kernel condition for a presentation
is a consequence of this bound and is not included as an assumption.
-/

@[expose] public section

namespace Parafree

universe u v w

namespace Dehn

variable {α : Type u} {β : Type v}

def letter (l : α × Bool) : FreeGroup α :=
  if l.2 then FreeGroup.of l.1 else (FreeGroup.of l.1)⁻¹

inductive Spells : FreeGroup α → ℕ → Prop
  | nil : Spells 1 0
  | cons (l : α × Bool) {w : FreeGroup α} {n : ℕ} :
      Spells w n → Spells (letter l * w) (n+1)

theorem Spells.single (l : α × Bool) : Spells (letter l) 1 := by
  simpa only [mul_one] using Spells.cons l Spells.nil

theorem Spells.mul {a b : FreeGroup α} {m n : ℕ}
    (ha : Spells a m) (hb : Spells b n) : Spells (a * b) (m + n) := by
  induction ha with
  | nil => simpa only [one_mul, zero_add] using hb
  | cons l h ih =>
    rw [mul_assoc, Nat.succ_add]
    exact .cons l ih

theorem exists_spelling (a : FreeGroup α) : ∃ n, Spells a n := by
  induction a using FreeGroup.induction_on with
  | C1 => exact ⟨0, .nil⟩
  | of x => exact ⟨1, Spells.single (x,true)⟩
  | inv_of x _ => exact ⟨1, Spells.single (x,false)⟩
  | mul a b ha hb =>
    obtain ⟨m,hm⟩ := ha
    obtain ⟨n,hn⟩ := hb
    exact ⟨m+n, hm.mul hn⟩

theorem Spells.zero {w : FreeGroup α} (h : Spells w 0) : w = 1 := by
  cases h
  rfl

inductive Fills (R : Set (FreeGroup α)) : FreeGroup α → ℕ → Prop
  | empty : Fills R 1 0
  | cell {r : FreeGroup α} : r ∈ R → Fills R r 1
  | inv {x : FreeGroup α} {n : ℕ} : Fills R x n → Fills R x⁻¹ n
  | conj (g : FreeGroup α) {x : FreeGroup α} {n : ℕ} :
      Fills R x n → Fills R (g * x * g⁻¹) n
  | mul {x y : FreeGroup α} {n m : ℕ} : Fills R x n → Fills R y m → Fills R (x * y) (n+m)
  | weaken {x : FreeGroup α} {n m : ℕ} : Fills R x n → n ≤ m → Fills R x m

namespace Fills

variable {R : Set (FreeGroup α)} {x : FreeGroup α} {n : ℕ}

theorem mem (h : Fills R x n) : x ∈ Subgroup.normalClosure R := by
  induction h with
  | empty => exact Subgroup.one_mem _
  | cell hr => exact Subgroup.subset_normalClosure hr
  | inv _ ih => exact Subgroup.inv_mem _ ih
  | conj g _ ih => exact Subgroup.Normal.conj_mem inferInstance _ ih g
  | mul _ _ i j => exact Subgroup.mul_mem _ i j
  | weaken _ _ ih => exact ih

theorem map (h : Fills R x n) (f : FreeGroup α →* FreeGroup β)
    {T : Set (FreeGroup β)} (hf : ∀ r ∈ R, f r ∈ T) : Fills T (f x) n := by
  induction h with
  | empty => rw [map_one]; exact .empty
  | cell hr => exact .cell (hf _ hr)
  | inv _ ih => rw [map_inv]; exact .inv ih
  | conj g _ ih => rw [map_mul, map_mul, map_inv]; exact .conj _ ih
  | mul _ _ i j => rw [map_mul]; exact .mul i j
  | weaken _ h ih => exact .weaken ih h

theorem trans {a b c : FreeGroup α} {n m : ℕ}
    (h : Fills R (a * b⁻¹) n) (h' : Fills R (b * c⁻¹) m) :
    Fills R (a * c⁻¹) (n+m) := by
  simpa only [mul_assoc, inv_mul_cancel_left] using h.mul h'

theorem left {a b : FreeGroup α} (g : FreeGroup α) (h : Fills R (a * b⁻¹) n) :
    Fills R ((g * a) * (g * b)⁻¹) n := by
  simpa only [mul_inv_rev, mul_assoc] using h.conj g

theorem right {a b : FreeGroup α} (g : FreeGroup α) (h : Fills R (a * b⁻¹) n) :
    Fills R ((a * g) * (b * g)⁻¹) n := by
  simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using h

end Fills

/-- A finite system of relators with a uniform linear area bound. -/
structure Presentation (G : Type u) [Group G] (α : Type v) where
  eval : FreeGroup α →* G
  onto : Function.Surjective eval
  rels : Set (FreeGroup α)
  finite : rels.Finite
  valid : rels ⊆ (eval.ker : Set (FreeGroup α))
  rate : ℕ
  linear : ∀ (x : FreeGroup α) (n : ℕ), Spells x n → eval x = 1 →
    Fills rels x (rate * n)

variable {G : Type u} [Group G] (P : Presentation G α)

theorem Presentation.kernel : Subgroup.normalClosure P.rels = P.eval.ker := by
  apply le_antisymm (Subgroup.normalClosure_le_normal P.valid)
  intro x hx
  obtain ⟨n,hn⟩ := exists_spelling x
  exact (P.linear x n hn (MonoidHom.mem_ker.mp hx)).mem

include P in
theorem Presentation.fp [Finite α] : Group.IsFinitelyPresented G :=
  Group.IsFinitelyPresented.of_surjective P.eval P.onto ⟨P.rels,P.finite,P.kernel⟩

def Presentation.transport {H : Type w} [Group H] (e : G ≃* H) : Presentation H α where
  eval := e.toMonoidHom.comp P.eval
  onto := e.surjective.comp P.onto
  rels := P.rels
  finite := P.finite
  valid := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    change e (P.eval x) = 1
    rw [MonoidHom.mem_ker.mp (P.valid hx), map_one]
  rate := P.rate
  linear x n hw hx := P.linear x n hw (e.injective (hx.trans e.map_one.symm))

end Dehn

/-- The linear isoperimetric definition of a word-hyperbolic group. -/
def WordHyperbolic (G : Type u) [Group G] : Prop :=
  ∃ (α : Type u) (_ : Finite α), Nonempty (Dehn.Presentation G α)

/-- Consequence D. -/
def LocallyHyperbolic (G : Type u) [Group G] : Prop :=
  ∀ L : Subgroup G, L.FG → WordHyperbolic L

variable {G H : Type u} [Group G] [Group H]

theorem WordHyperbolic.fp (h : WordHyperbolic G) : Group.IsFinitelyPresented G := by
  obtain ⟨α, ha, ⟨P⟩⟩ := h
  exact P.fp

theorem WordHyperbolic.of_equiv (h : WordHyperbolic G) (e : G ≃* H) :
    WordHyperbolic H := by
  obtain ⟨α, ha, ⟨P⟩⟩ := h
  exact ⟨α,ha,⟨P.transport e⟩⟩

end Parafree
