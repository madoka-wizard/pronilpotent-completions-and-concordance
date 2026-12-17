module

public import Parafree.ProClosure
import Lean.Elab.Tactic.Omega

/-!
# An equivariant realization of the cosets of the derivation closure
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u

open Fractions

variable {p : ℕ} {G K : Type u} [Group G] [Group K] {M : Model G p}
  {T : Tower G} {S : System T M} {m : ℕ} {A : Family M.act} {L : Window S m}
  {H : Subgroup G} {B : RelativeFamily M.act H}

structure AffineImage (i : K →* G) (H : Subgroup G) where
  V : Type u
  I : Type u
  Z : Type
  [action : MulAction K V]
  [cells : MulAction K I]
  [finite : Finite Z]
  world : Almost.World K V I Z
  val : G → V
  eq : ∀ g h, val g = val h ↔ g⁻¹*h ∈ H
  move : ∀ k g, val (i k*g) = k • val g

attribute [instance] AffineImage.action AffineImage.cells AffineImage.finite

theorem retained (R : Prepared L A) (i : A.I) (x y : G) :
    (∀ t s, R.trunc x (i,t,s) = R.trunc y (i,t,s)) ↔ A.val i x = A.val i y := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply R.right_detect (sub_mem (A.mem _ _) (A.mem _ _))
    intro t
    rw [sub_mul]
    apply L.two_signs ((R.ready i x t).sub (R.ready i y t))
    intro s g hg hw
    let z : Prepared.Index L A := (i,t,s)
    have hc := (R.trunc_cut x z).sub (R.entry_mem x z) (R.entry_mem y z) (R.trunc_cut y z)
    rw [show R.trunc x z = R.trunc y z from h t s,sub_self] at hc
    exact hc.zero hg hw
  intro he t s
  apply M.on_inj (T.H m)
  apply (R.trunc_cut x (i,t,s)).unique
  change L.Cut s (A.val i x * M.act (R.r t)⁻¹) _
  rw [he]
  exact R.trunc_cut y (i,t,s)

abbrev RelIndex (_L : Window S m) (B : RelativeFamily M.act H) :=
  B.I × (G ⧸ T.H m) × Bool

variable (R : Prepared L (B.join A))

def relTrunc (g : G) (z : RelIndex L B) : GroupRing (T.H m) p :=
  R.trunc g (Sum.inr z.1,z.2)

def relBundle : Bundle L.W.char.ker (T.H m) p (RelIndex L B) where
  act := L.W.char.ker.subtype
  inj := L.W.char.ker.subtype_injective
  val g := relTrunc R g.val.val
  mul g h z := R.trunc_mul g h.val.val (Sum.inr z.1,z.2)

def relVertex (g : G) : (relBundle R).Vertex := ⟨relTrunc R g⟩

theorem relVertex_eq (g h : G) : relVertex R g = relVertex R h ↔ g⁻¹*h ∈ H := by
  rw [← B.detects]
  constructor
  · intro he i
    apply (retained R (Sum.inr i) g h).mp
    exact fun t s => congrFun (congrArg Bundle.Vertex.coord he) (i,t,s)
  intro he
  apply Bundle.Vertex.ext
  funext z
  exact (retained R (Sum.inr z.1) g h).mpr (he z.1) z.2.1 z.2.2

theorem relVertex_move (k : L.W.char.ker) (g : G) :
    relVertex R (k.val.val*g) = k • relVertex R g := by
  apply Bundle.Vertex.ext
  funext z
  exact (R.trunc_mul k g (Sum.inr z.1,z.2)).trans (add_comm _ _)

def relative_image (R : Prepared L (B.join A)) : AffineImage (kernelInclusion L.W.char) H := by
  let _ := NeZero.mk S.prime.ne_zero
  exact ⟨_,_,_,(relBundle R).world,relVertex R,relVertex_eq R,relVertex_move R⟩

end Parafree.Pro
