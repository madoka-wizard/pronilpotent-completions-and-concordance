module

public import Parafree.AffineFreeness
import Lean.Elab.Tactic.Omega

/-!
# Affine actions on a finite family of regular modules of a larger group
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w
open MulAction

variable {K : Type u} [Group K] {H : Type v} [Group H] {p : ℕ} {I : Type w}

/-- The basis is free for K because the map into H is injective. -/
structure Bundle (K : Type u) [Group K] (H : Type v) [Group H] (p : ℕ) (I : Type w) where
  act : K →* H
  inj : Function.Injective act
  val : K → I → GroupRing H p
  mul : ∀ g h i, val (g*h) i = val g i + regular H p (act g) * val h i

namespace Bundle

variable (c : Bundle K H p I)

@[ext] structure Vertex (_c : Bundle K H p I) where
  coord : I → GroupRing H p

structure Cell (_c : Bundle K H p I) where
  row : I
  col : H

instance : MulAction K c.Cell where
  smul g z := ⟨z.row,c.act g*z.col⟩
  one_smul z := by change Cell.mk z.row (c.act 1*z.col) = z;rw [map_one,one_mul]
  mul_smul g h z := by
    change Cell.mk z.row (c.act (g*h)*z.col) = Cell.mk z.row (c.act g*(c.act h*z.col))
    rw [map_mul,mul_assoc]

noncomputable instance : MulAction K c.Vertex where
  smul g v := ⟨fun i => regular H p (c.act g) * v.coord i + c.val g i⟩
  one_smul v := by
    apply Vertex.ext
    funext i
    change regular H p (c.act 1) * v.coord i + c.val 1 i = v.coord i
    have he := c.mul 1 1 i
    rw [one_mul,map_one,map_one,one_mul] at he
    have hz : c.val 1 i = 0 := (add_right_cancel ((zero_add (c.val 1 i)).trans he)).symm
    rw [map_one,map_one,one_mul,hz,add_zero]
  mul_smul g h v := by
    apply Vertex.ext
    funext i
    change regular H p (c.act (g*h)) * v.coord i + c.val (g*h) i =
      regular H p (c.act g) * (regular H p (c.act h) * v.coord i + c.val h i) + c.val g i
    rw [map_mul,map_mul,mul_assoc,c.mul,mul_add,add_assoc,add_comm (c.val g i)]

theorem fixed {v : c.Vertex} {g : K} (hg : g ∈ stabilizer K v) (i : I) :
    regular H p (c.act g) * v.coord i + c.val g i = v.coord i :=
  congrFun (congrArg Vertex.coord (show g • v = v from hg)) i

noncomputable def entry (v : c.Vertex) (i : c.Cell) : ZMod p :=
  (v.coord i.row).coeff i.col

theorem finite_entry [Finite I] (v : c.Vertex) : (Function.support (c.entry v)).Finite := by
  let S (i : I) : Set c.Cell :=
    (fun g : H => (⟨i,g⟩ : c.Cell)) '' Function.support (v.coord i).coeff
  have hf : (⋃ i, S i).Finite :=
    Set.finite_iUnion (fun i => (v.coord i).coeff.hasFiniteSupport.image _)
  apply hf.subset
  rintro ⟨i,g⟩ h
  exact Set.mem_iUnion.mpr ⟨i,g,h,rfl⟩

theorem entry_move (g : K) (v : c.Vertex) (i : c.Cell) :
    c.entry (g • v) (g • i) = c.entry v i + (c.val g i.row).coeff (c.act g*i.col) := by
  change (regular H p (c.act g) * v.coord i.row + c.val g i.row).coeff (c.act g*i.col) = _
  rw [MonoidAlgebra.coeff_add,Finsupp.add_apply,MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single_mul_apply,inv_mul_cancel_left,one_mul]
  rfl

noncomputable def world [Finite I] : Almost.World K c.Vertex c.Cell (ZMod p) where
  base := ⟨0⟩
  atCoord := c.entry
  inj := by
    intro x y he
    apply Vertex.ext
    funext i
    exact MonoidAlgebra.ext (Finsupp.ext fun g => congrFun he ⟨i,g⟩)
  finite := by
    intro x y
    refine ((c.finite_entry x).union (c.finite_entry y)).subset ?_
    intro i hi
    change c.entry x i ≠ c.entry y i at hi
    change c.entry x i ≠ 0 ∨ c.entry y i ≠ 0
    exact or_iff_not_imp_left.mpr fun hn => fun h => hi ((not_not.mp hn).trans h.symm)
  realize := by
    intro f h
    have h' : (Function.support f).Finite := by
      change {i | f i ≠ 0}.Finite
      simpa only [entry,Pi.zero_apply,MonoidAlgebra.coeff_zero,Finsupp.zero_apply] using h
    let row (i : I) (g : H) := f ⟨i,g⟩
    have hf (i : I) : (Function.support (row i)).Finite := by
      refine (h'.image Cell.col).subset ?_
      intro g hg
      exact ⟨⟨i,g⟩,hg,rfl⟩
    refine ⟨⟨fun i => MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _ (hf i))⟩,?_⟩
    funext ⟨i,g⟩
    rfl
  free := by
    intro i g h he
    exact c.inj (mul_right_cancel (show c.act g*i.col = c.act h*i.col from congrArg Cell.col he))
  move := by
    intro g x y i
    rw [entry_move,entry_move,add_left_inj]

theorem free [Finite I] [Countable K] [NeZero p] (hf : NoFiniteSubgroups K)
    (hr : ResiduallyP K 2) (hs : ∀ v : c.Vertex, IsCyclic (stabilizer K v)) :
    IsFreeGroup K :=
  c.world.isFreeGroup hf hr (fun v => hf.free_cyclic _ (hs v))

end Bundle

end Parafree.Fractions
