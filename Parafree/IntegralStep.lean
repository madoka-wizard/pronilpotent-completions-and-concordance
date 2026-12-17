module

public import Parafree.SeriesSystem
public import Parafree.PrimeCoefficients
import Lean.Elab.Tactic.Omega

/-!
# A conjugation invariant subring defined by two expansions
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

namespace System

variable (P : System T M) {i j m : ℕ} {x y : M.D}

/-- Both signs and all conjugates are tested. -/
def Test (i : ℕ) (B : Coeff M.act (T.N (i+1))) (x : M.D) : Prop :=
  x ∈ hull M.act (T.N i) ∧ ∀ s g, (P.axis i s).Fits B (conj M.act g x)

variable {P} {B : Coeff M.act (T.N (i+1))}

theorem Test.group {t : G} (ht : t ∈ T.N i) :
    P.Test i B (M.act t) := by
  refine ⟨in_hull ht,fun s g => ?_⟩
  rw [conj_act]
  exact Axis.fits_act _ _ ((T.core_normal _).conj_mem _ ht g)

theorem Test.zero : P.Test i B 0 := by
  refine ⟨zero_mem _,fun s g => ?_⟩
  rw [map_zero]
  exact Axis.fits_scalar _ B.ring.zero_mem

theorem Test.add (hx : P.Test i B x) (hy : P.Test i B y) : P.Test i B (x+y) := by
  refine ⟨add_mem hx.1 hy.1,fun s g => ?_⟩
  rw [map_add,Axis.Fits,Axis.add _ (conj_mem g hx.1) (conj_mem g hy.1)]
  exact Skew.Grade.Good.add (hx.2 s g) (hy.2 s g)

theorem Test.mul (hx : P.Test i B x) (hy : P.Test i B y) : P.Test i B (x*y) := by
  refine ⟨mul_mem hx.1 hy.1,fun s g => ?_⟩
  rw [map_mul,Axis.Fits,Axis.mul _ (conj_mem g hx.1) (conj_mem g hy.1)]
  exact Skew.Grade.Good.mul (hx.2 s g) (hy.2 s g)

theorem Test.neg (hx : P.Test i B x) : P.Test i B (-x) := by
  refine ⟨neg_mem hx.1,fun s g => ?_⟩
  rw [map_neg,Axis.Fits,Axis.neg _ (conj_mem g hx.1)]
  exact Skew.Grade.Good.neg (hx.2 s g)

theorem Test.stable (g : G) (hx : P.Test i B x) : P.Test i B (conj M.act g x) := by
  refine ⟨conj_mem _ hx.1,fun s t => ?_⟩
  rw [Coeff.conj_iter]
  exact hx.2 _ _

theorem Test.raise {C : Coeff M.act (T.N (i+1))}
    (hle : B.ring ≤ C.ring) (hx : P.Test i B x) : P.Test i C x :=
  ⟨hx.1,fun s t => Axis.fits_mono hle (conj_mem t hx.1) (hx.2 s t)⟩

theorem Test.take (hx : P.Test i B x) (s : Bool) :
    (P.axis i s).take x ∈ B.ring := by
  have hh := hx.2 s 1
  rw [Coeff.conj_unit] at hh
  exact Layer.Hom.at_zero (L := (P.axis i s).toLayer) (A := B) (hh 0)

def next (P : System T M) (i : ℕ) (B : Coeff M.act (T.N (i+1))) :
    Coeff M.act (T.N i) where
  ring :=
    { carrier := {x | P.Test i B x}
      one_mem' := by simpa only [map_one,Set.mem_ofPred_eq] using
        (Test.group (P := P) (B := B) (T.N i).one_mem)
      zero_mem' := Test.zero
      add_mem' := Test.add
      mul_mem' := Test.mul
      neg_mem' := Test.neg }
  group := Test.group
  stable := fun g _ hx => Test.stable g hx
  le := fun _ h => h.1

end System

end Parafree.Fractions
