module

public import Mathlib.GroupTheory.Index

/-!
# Compact special groups in terms of edge paths

We use the finite two-skeleton description (Haglund–Wise, Theorem 4.2).
A signed generator labels each oriented edge. At a vertex at most one
edge has any given label, and every corner with commuting labels has a
square. The inverse edges and the squares are the relations on paths.
Higher cubes do not enter the fundamental group.

A marking records the product of a path in the proposed fundamental
group. Surjectivity on based loops and the universal property for flat
edge assignments specify the fundamental group of this two-skeleton.
-/

@[expose] public section

namespace Parafree.Special

universe u v w

abbrev Dir (α : Type u) := α × Bool

variable {α V : Type u}

def flip (d : Dir α) : Dir α := (d.1, !d.2)

@[simp] theorem flip_fst (d : Dir α) : (flip d).1 = d.1 := rfl

@[simp] theorem flip_flip (d : Dir α) : flip (flip d) = d := by simp [flip]

@[simp] theorem flip_ne (d : Dir α) : flip d ≠ d := by
  rintro h
  have he := congrArg Prod.snd h
  cases hd : d.2 <;> simp [flip,hd] at he

/-- The graph defining the target Salvetti complex. -/
structure Graph (α : Type u) where
  adj : α → α → Prop
  sym : ∀ {i j}, adj i j → adj j i
  loopless : ∀ i, ¬ adj i i

/-- Combinatorial local isometry on the two-skeleton. -/
structure Complex (α V : Type u) where
  graph : Graph α
  edge : V → Dir α → V → Prop
  reverse : ∀ {x d y}, edge x d y → edge y (flip d) x
  unique : ∀ {x d y z}, edge x d y → edge x d z → y = z
  square : ∀ {x d y e z}, edge x d y → edge y e z → graph.adj d.1 e.1 →
    ∃ t, edge x e t ∧ edge t d z

variable {G : Type v} [Group G] {D : Type w} [Group D] (C : Complex α V)

abbrev Weight (α V : Type u) (G : Type v) := V → Dir α → V → G

structure Flat (a : Weight α V G) : Prop where
  reverse : ∀ {x d y}, C.edge x d y → a x d y * a y (flip d) x = 1
  square : ∀ {x d y e z t}, C.edge x d y → C.edge y e z →
    C.graph.adj d.1 e.1 → C.edge x e t → C.edge t d z →
      a x d y * a y e z = a x e t * a t d z

/-- Two ordered products along the very same path. -/
inductive Walk (a : Weight α V G) (b : Weight α V D) : V → V → G → D → ℕ → Prop
  | nil (x : V) : Walk a b x x 1 1 0
  | cons {x y z : V} {d : Dir α} {g : G} {h : D} {n : ℕ} :
      C.edge x d y → Walk a b y z g h n →
      Walk a b x z (a x d y * g) (b x d y * h) (n+1)

variable {C}

theorem Walk.changeWeights {a : Weight α V G} {b : Weight α V D}
    {x y : V} {g : G} {h : D} {n : ℕ} (p : Walk C a b x y g h n)
    {E : Type*} [Group E] (c : Weight α V E) : ∃ t, Walk C a c x y g t n := by
  induction p with
  | nil v => exact ⟨1, .nil v⟩
  | cons h _ ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨_, .cons h ht⟩

theorem Walk.append {a : Weight α V G} {b : Weight α V D}
    {x y z : V} {g g' : G} {h h' : D} {m n : ℕ}
    (p : Walk C a b x y g h m) (q : Walk C a b y z g' h' n) :
    Walk C a b x z (g * g') (h * h') (m+n) := by
  induction p with
  | nil v => simpa only [one_mul, zero_add] using q
  | cons he _ ih =>
    rw [mul_assoc, mul_assoc, Nat.succ_add]
    exact .cons he (ih q)

structure Model (G : Type u) [Group G] (α V : Type u) where
  space : Complex α V
  root : V
  mark : Weight α V G
  flat : Flat space mark
  connected : ∀ y, ∃ g n, Walk space mark mark root y g g n
  generates : ∀ g, ∃ n, Walk space mark mark root root g g n
  universal : ∀ (D : Type u) [Group D] (b : Weight α V D), Flat space b →
    ∃ f : G →* D, ∀ {g h n}, Walk space mark b root root g h n → f g = h

end Parafree.Special

namespace Parafree

universe u

def CompactSpecial (G : Type u) [Group G] : Prop :=
  ∃ (α V : Type u) (_ : Finite α) (_ : Finite V), Nonempty (Special.Model G α V)

def VirtuallyCompactSpecial (G : Type u) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ CompactSpecial H

end Parafree
