module

public import Parafree.StackReduction
public import Parafree.VertexInduction
public import Parafree.BoundedFragments
import Lean.Elab.Tactic.Omega

/-!
# The marked-block estimate for the boundary of each region
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

variable {P} {a b : P.Side} {l p q r : List P.Side} {C : ℕ}

def Side.block (a : P.Side) : P.Block := ⟨P.word a.val,a.mark⟩

theorem Side.block_good (hc : 1 ≤ C) (hp : P.Penetration C) (a : P.Side) :
    a.block.Good C := by
  refine ⟨P.reduced _,?_,?_⟩
  · intro hm
    cases a with
    | stick => contradiction
    | up => contradiction
    | down x _ => exact P.pure_word x
  intro hm u hu he
  cases a with
  | stick x hx => exact hu.length_le.trans (hx.trans hc)
  | up x _ => exact hp _ ⟨x,rfl⟩ _ hu he
  | down => contradiction

theorem Side.down_of_mark (hm : a.mark = true) :
    ∃ (x : P.A) (w : P.Input) (n k : ℕ) (h : P.Span w (P.β x) n k), a = Side.down x h := by
  cases a with
  | stick => contradiction
  | up => contradiction
  | down x h => exact ⟨x,_,_,_,h,rfl⟩

theorem read_blocks (l : List P.Side) : P.read (Block.flat (l.map Side.block)) = inside l := by
  induction l with
  | nil => exact P.read_nil
  | cons a l ih =>
    rw [List.map_cons,Block.flat,P.read_append,ih,inside_cons]
    rw [Side.block,P.read_word]

theorem total_blocks (l : List P.Side) : Block.total (l.map Side.block) = charge l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,Block.total,ih,charge_cons]; rfl

theorem Tight.guard (h : P.Tight (p ++ (a :: (q ++ b :: r)))) :
    a.block.Guard b.block (inside q) := by
  intro ha hb
  obtain ⟨x,u,n,k,h₁,rfl⟩ := Side.down_of_mark (a := a) ha
  obtain ⟨y,v,m,j,h₂,rfl⟩ := Side.down_of_mark (a := b) hb
  exact h.shortcut h₁ h₂

theorem Tight.safe (h : P.Tight (p ++ (a::l))) : a.block.Safe 1 (l.map Side.block) := by
  rw [Block.safe_iff]
  intro s d t he
  obtain ⟨q,m,rfl,rfl,hm⟩ := List.map_eq_append_iff.mp he
  obtain ⟨b,r,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp hm
  rw [one_mul,read_blocks]
  exact h.guard

theorem Tight.compatible (hc : 1 ≤ C) (hp : P.Penetration C) (h : P.Tight (p++l)) :
    Block.Compatible (l.map Side.block) C := by
  induction l generalizing p with
  | nil => trivial
  | cons a l ih =>
    rw [List.map_cons,Block.Compatible]
    refine ⟨a.block_good hc hp,h.safe,ih (p := p++[a]) ?_⟩
    rw [List.append_assoc,List.singleton_append]
    exact h

theorem local_bound (hc : 1 ≤ C) (hp : P.Penetration C) : P.LocalBound (2*C) := by
  intro l ht
  have hh := Tight.compatible (p := []) (l := l) hc hp ht
  have h := Block.closed hh (by rw [read_blocks]; exact ht.1)
  rwa [total_blocks,List.length_map] at h

end Parafree.Coherence.SplitHNN

end

/-!
## Linear Dehn function for the separated HNN presentation
-/

noncomputable section

namespace Parafree.Coherence.SplitHNN

open scoped Classical
open Dehn

universe u

variable {G : Type u} [Group G] (P : SplitHNN G)

include P in
theorem hyperbolic : WordHyperbolic G := by
  obtain ⟨C,hC⟩ := P.penetration
  have hh : P.Penetration (C+1) :=
    fun x hx u hu hp => (hC x hx u hu hp).trans (Nat.le_succ C)
  exact (local_bound (Nat.succ_pos _) hh).hyperbolic

end Parafree.Coherence.SplitHNN

end
