module

public import Parafree.WallTree
public import Mathlib.GroupTheory.CoprodI
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The tree of a free product with arbitrary index set
-/

noncomputable section

namespace Parafree.Adic.Star

open Monoid.CoprodI MulAction
open scoped Classical

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]


/-- The extra type of vertex corresponds to the trivial central group in the
star of groups. A peripheral vertex is recorded by its shortest word. -/
inductive Vertex (B : ι → Type) [∀ i, Group (B i)]
  | core (w : Word B)
  | leaf (i : ι) (w : Word B) (h : w.fstIdx ≠ some i)

open Vertex

def hub (i : ι) (w : Word B) : Vertex B :=
  leaf i (Word.equivPair i w).tail (Word.equivPair i w).fstIdx_ne

theorem hub_of_ne (i : ι) (w : Word B) (h : w.fstIdx ≠ some i) :
    hub i w = leaf i w h := by
  unfold hub
  simp only [Word.equivPair_eq_of_fstIdx_ne h]

theorem hub_smul {i : ι} (a : B i) (w : Word B) : hub i (of a • w) = hub i w := by
  unfold hub
  simp only [Word.equivPair_smul_same]

def up : Vertex B → Vertex B
  | core w => match w.fstIdx with
    | none => core w
    | some i => hub i w
  | leaf _ w _ => core w

def height : Vertex B → ℕ
  | core w => 2 * w.toList.length
  | leaf _ w _ => 2 * w.toList.length + 1

theorem decreases (v : Vertex B) (hv : v ≠ core Word.empty) : height (up v) < height v := by
  cases v with
  | leaf i w h => exact Nat.lt_succ_self _
  | core w =>
    induction w using Word.consRecOn with
    | empty => exact (hv rfl).elim
    | cons i m w h1 h2 _ =>
      rw [up, Word.fstIdx_cons]
      change height (hub i _) < _
      rw [Word.cons_eq_smul (m := m) (ls := w) (h1 := h1) (h2 := h2), hub_smul,
        hub_of_ne i w h1, ← Word.cons_eq_smul (h1 := h1) (h2 := h2)]
      simp only [height, Word.cons_toList, List.length_cons]
      omega

def tree (B : ι → Type) [∀ i, Group (B i)] : RootedTree (Vertex B) where
  root := core Word.empty
  parent := up
  depth := height
  closer := decreases
  forward := fun v => match v with
    | core _ => false
    | leaf .. => true

def inc (x y : Vertex B) : Prop := ∃ w i, x = core w ∧ y = hub i w

theorem edge_inc (e : (tree B).Edge) : inc ((tree B).src e) ((tree B).dst e) := by
  rcases e with ⟨v,hv⟩
  cases v with
  | leaf i w h => exact ⟨w,i,rfl,(hub_of_ne i w h).symm⟩
  | core w =>
    induction w using Word.consRecOn with
    | empty => exact (hv rfl).elim
    | cons i m w h1 h2 _ =>
      refine ⟨_,i,rfl,?_⟩
      change up (core (Word.cons m w h1 h2)) = _
      rw [up,Word.fstIdx_cons]

theorem inc_edge (x y : Vertex B) (h : inc x y) :
    ∃ e : (tree B).Edge, (tree B).src e = x ∧ (tree B).dst e = y := by
  obtain ⟨w,i,rfl,rfl⟩ := h
  by_cases hw : w.fstIdx = some i
  · have hn : core w ≠ (tree B).root := by
      intro h
      have hw' : w = Word.empty := Vertex.core.inj h
      subst w
      cases hw
    refine ⟨⟨core w,hn⟩,rfl,?_⟩
    change up (core w) = _
    rw [up,hw]
  exact ⟨⟨leaf i w hw,by intro h; cases h⟩,rfl,(hub_of_ne i w hw).symm⟩

end Parafree.Adic.Star

end

/-!
## The action on reduced words and on the oriented tree
-/

noncomputable section

namespace Parafree.Adic.Star

open Monoid.CoprodI MulAction
open scoped Classical

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]


open Vertex

theorem prod_word (g : Monoid.CoprodI B) : (Word.equiv g).prod = g :=
  Word.equiv.symm_apply_apply _

theorem word_prod (w : Word B) : Word.equiv w.prod = w :=
  Word.equiv.apply_symm_apply _

def turn (g : Monoid.CoprodI B) (w : Word B) : Word B := Word.equiv (w.prod * g⁻¹)

theorem turn_smul (g : Monoid.CoprodI B) {i : ι} (a : B i) (w : Word B) :
    turn g (of a • w) = of a • turn g w := by
  apply Word.equiv.symm.injective
  change (turn g (of a • w)).prod = (of a • turn g w).prod
  simp only [turn, Word.prod_smul, prod_word, mul_assoc]

def act (g : Monoid.CoprodI B) : Vertex B → Vertex B
  | core w => core (turn g w)
  | leaf i w _ => hub i (turn g w)

theorem act_hub (g : Monoid.CoprodI B) (i : ι) (w : Word B) :
    act g (hub i w) = hub i (turn g w) := by
  let p := Word.equivPair i w
  change hub i (turn g p.tail) = hub i (turn g w)
  calc
    _ = hub i (of p.head • turn g p.tail) := (hub_smul _ _).symm
    _ = _ := by rw [← turn_smul,show of p.head • p.tail = w from
      Word.equivPair_head_smul_equivPair_tail w]

theorem turn_mul (g k : Monoid.CoprodI B) (w : Word B) :
    turn (g*k) w = turn g (turn k w) := by
  simp only [turn,mul_inv_rev,prod_word,mul_assoc]

instance : MulAction (Monoid.CoprodI B) (Vertex B) where
  smul := act
  one_smul v := by
    change act 1 v = v
    cases v with
    | core w => simp [act,turn,word_prod]
    | leaf i w h => simp [act,turn,word_prod,hub_of_ne i w h]
  mul_smul g k v := by
    change act (g*k) v = act g (act k v)
    cases v with
    | core w => simp only [act,turn_mul]
    | leaf i w h =>
      change hub i (turn (g*k) w) = act g (hub i (turn k w))
      rw [turn_mul,act_hub]

theorem edges {K : Type} [Group K] (σ : K →* Monoid.CoprodI B) (hs : Function.Injective σ) :
    let _ := MulAction.compHom (Vertex B) σ
    ∃ _ : MulAction K (tree B).Edge, (tree B).Compatible K ∧
      ∀ e : (tree B).Edge, stabilizer K e = ⊥ := by
  let _ := MulAction.compHom (Vertex B) σ
  apply RootedTree.edge_action _ inc edge_inc inc_edge
  · rintro _ _ ⟨w,i,rfl,rfl⟩ k
    exact ⟨turn (σ k) w,i,rfl,act_hub _ _ _⟩
  rintro _ _ ⟨w,i,rfl,rfl⟩ k h _
  have hx : turn (σ k) w = w := Vertex.core.inj h
  have he := congrArg Word.prod hx
  rw [turn,prod_word,mul_eq_left,inv_eq_one] at he
  exact hs (he.trans (map_one σ).symm)

end Parafree.Adic.Star

end

/-!
## Equality of marked vertices detects cosets of factors
-/

noncomputable section

namespace Parafree.Adic.Star

open Monoid.CoprodI MulAction
open scoped Classical

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]


open Vertex

def mark (i : ι) (g : Monoid.CoprodI B) : Vertex B := hub i (Word.equiv g⁻¹)

theorem act_mark (d : Monoid.CoprodI B) (i : ι) (g : Monoid.CoprodI B) :
    act d (mark i g) = mark i (d*g) := by
  rw [mark,mark,act_hub,turn,prod_word,mul_inv_rev]

def index : Vertex B → Option ι
  | core _ => none
  | leaf i _ _ => some i

def shortest : Vertex B → Word B
  | core w => w
  | leaf _ w _ => w

theorem mark_index {i j : ι} {g h : Monoid.CoprodI B} (he : mark i g = mark j h) :
    i = j := Option.some.inj (congrArg index he)

theorem mark_eq {i : ι} {g h : Monoid.CoprodI B} :
    mark i g = mark i h ↔ ∃ a : B i, h⁻¹*g = of a := by
  let p := Word.equivPair i (Word.equiv g⁻¹)
  let q := Word.equivPair i (Word.equiv h⁻¹)
  have ep : g⁻¹ = of p.head * p.tail.prod := by
    rw [← Word.prod_smul,show of p.head • p.tail = Word.equiv g⁻¹ from
      Word.equivPair_head_smul_equivPair_tail _,prod_word]
  have eq : h⁻¹ = of q.head * q.tail.prod := by
    rw [← Word.prod_smul,show of q.head • q.tail = Word.equiv h⁻¹ from
      Word.equivPair_head_smul_equivPair_tail _,prod_word]
  constructor
  · intro hm
    have e : p.tail = q.tail := congrArg shortest hm
    refine ⟨q.head*p.head⁻¹,?_⟩
    rw [eq,← inv_inv g,ep,e,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,map_mul,map_inv]
  rintro ⟨a,ha⟩
  have hw : Word.equiv h⁻¹ = of a • Word.equiv g⁻¹ := by
    apply Word.equiv.symm.injective
    change (Word.equiv h⁻¹).prod = (of a • Word.equiv g⁻¹).prod
    rw [prod_word,Word.prod_smul,prod_word,← ha,mul_inv_cancel_right]
  rw [mark, mark, hw, hub_smul]

end Parafree.Adic.Star

end
