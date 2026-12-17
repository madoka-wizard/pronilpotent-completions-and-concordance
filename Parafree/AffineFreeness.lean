module

public import Parafree.AffineLimit
import Lean.Elab.Tactic.Omega

/-!
# Freeness for affine actions on free group-ring modules
-/

@[expose] public section

namespace Parafree.FreeCocycle

universe u v
open MulAction

variable {G : Type u} [Group G] {J : Type v} {p : ℕ}


/-- Only the second coordinate carries the regular action. -/
local instance coordAction : MulAction G (J × G) where
  smul g i := (i.1,g*i.2)
  one_smul i := by change (i.1,1*i.2) = i; rw [one_mul]
  mul_smul g h i := by change (i.1,g*h*i.2) = (i.1,g*(h*i.2)); rw [mul_assoc]

variable (c : FreeCocycle G p J)

noncomputable def entry (v : c.Vertex) (i : J × G) : ZMod p :=
  (v.coord i.1).coeff i.2

theorem finite_entry (v : c.Vertex) : (Function.support (c.entry v)).Finite := by
  let f := (v.coord.mapRange MonoidAlgebra.coeff MonoidAlgebra.coeff_zero).uncurry
  have he : c.entry v = f := by
    funext ⟨j,g⟩
    simp only [f,Finsupp.uncurry_apply_pair,Finsupp.mapRange_apply,entry]
  rw [he]
  exact f.hasFiniteSupport

theorem entry_move (g : G) (v : c.Vertex) (i : J × G) :
    c.entry (g • v) (g • i) = c.entry v i + (c.val g i.1).coeff (g*i.2) := by
  change ((regular G p g • v.coord + c.val g) i.1).coeff (g*i.2) = _
  rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,MonoidAlgebra.coeff_add,
    Finsupp.add_apply,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_single_mul_apply,
    inv_mul_cancel_left,one_mul]
  rfl

noncomputable def world : Almost.World G c.Vertex (J × G) (ZMod p) where
  base := ⟨0⟩
  atCoord := c.entry
  inj := by
    intro x y he
    apply Vertex.ext
    apply Finsupp.ext
    intro j
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro g
    exact congrFun he (j,g)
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
      simpa only [entry,Finsupp.zero_apply,MonoidAlgebra.coeff_zero] using h
    let a := Finsupp.ofSupportFinite f h'
    refine ⟨⟨a.curry.mapRange MonoidAlgebra.ofCoeff MonoidAlgebra.ofCoeff_zero⟩,?_⟩
    funext ⟨j,g⟩
    simp only [entry,Finsupp.mapRange_apply,MonoidAlgebra.coeff_ofCoeff,
      Finsupp.curry_apply,a,Finsupp.ofSupportFinite_coe]
  free := by
    intro i g h he
    exact mul_right_cancel (show g*i.2 = h*i.2 from congrArg Prod.snd he)
  move := by
    intro g x y i
    rw [entry_move,entry_move,add_left_inj]

theorem isFreeGroup [Countable G] [NeZero p] (hf : NoFiniteSubgroups G)
    (hr : ResiduallyP G 2) (hs : ∀ v : c.Vertex, IsCyclic (stabilizer G v)) :
    IsFreeGroup G :=
  c.world.isFreeGroup hf hr (fun v => hf.free_cyclic _ (hs v))

end Parafree.FreeCocycle
