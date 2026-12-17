module

public import Parafree.PreparedFamily
public import Parafree.RegularBundle
import Lean.Elab.Tactic.Omega

/-!
# The cocycle of retained coefficients and its affine fixed point equations
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

variable {P : System T M} {m : ℕ} {a b g t : G} {x y : M.D}

variable {A : Family M.act} {L : Window P m}

namespace Prepared

variable (R : Prepared L A)

noncomputable def trunc (g : G) (z : Index L A) : GroupRing (T.H m) p :=
  Classical.choose (L.integral_cut z.2.2 (R.ready z.1 g z.2.1) (R.entry_integral g z))

theorem trunc_cut (g : G) (z : Index L A) :
    L.Cut z.2.2 (R.entry g z) (M.on (T.H m) (R.trunc g z)) :=
  Classical.choose_spec (L.integral_cut z.2.2 (R.ready z.1 g z.2.1) (R.entry_integral g z))

theorem mem_kernel (g : L.W.char.ker) : g.val.val ∈ L.W.kernel := by
  refine ⟨g.val.property,?_⟩
  exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp g.property)

theorem trunc_mul (g : L.W.char.ker) (h : G) (z : Index L A) :
    R.trunc (g.val.val*h) z =
      R.trunc g.val.val z + regular (T.H m) p g.val * R.trunc h z := by
  apply M.on_inj (T.H m)
  rw [map_add,map_mul,M.on_reg]
  apply (R.trunc_cut _ z).unique
  rw [R.entry_mul]
  exact (R.trunc_cut _ z).add (R.entry_mem _ z)
    (mul_mem (System.act_all _ _) (R.entry_mem _ z))
    ((R.trunc_cut h z).left (R.entry_mem _ z) (mem_kernel g))

noncomputable def cocycle : Bundle L.W.char.ker (T.H m) p (Index L A) where
  act := L.W.char.ker.subtype
  inj := L.W.char.ker.subtype_injective
  val g := R.trunc g.val.val
  mul g h z := R.trunc_mul g h.val.val z

open MulAction

theorem fixed {v : R.cocycle.Vertex} {g : L.W.char.ker}
    (hg : g ∈ stabilizer L.W.char.ker v) (z : Index L A) :
    M.on (T.H m) (R.trunc g.val.val z) =
      (M.act g.val.val - 1) * (-M.on (T.H m) (v.coord z)) := by
  have he : regular (T.H m) p g.val * v.coord z + R.trunc g.val.val z = v.coord z :=
    R.cocycle.fixed hg z
  have hh := congrArg (M.on (T.H m)) he
  rw [map_add,map_mul,M.on_reg] at hh
  rw [mul_neg,sub_mul,one_mul,neg_sub]
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hh)

theorem fixed_cut {v : R.cocycle.Vertex} {g : L.W.char.ker}
    (hg : g ∈ stabilizer L.W.char.ker v) (z : Index L A) :
    L.Cut z.2.2 (R.entry g.val.val z)
      ((M.act g.val.val - 1) * (-M.on (T.H m) (v.coord z))) := by
  rw [← R.fixed hg z]
  exact R.trunc_cut _ z

end Prepared

end Parafree.Fractions
