module

public import Parafree.WeightSupport
import Lean.Elab.Tactic.Omega

/-!
# Truncation as a partial map into the integral group ring
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

variable {P : System T M} {m : ℕ} {a b g t : G} {x y : M.D}

namespace Window

variable (L : Window P m) (s : Bool)

/-- The output is a finite sum. It agrees with the prescribed side of
the expansion on H and vanishes on the other side. -/
def Cut (x u : M.D) : Prop :=
  Poly M.act (T.N m) (T.H m) u ∧ ∀ g ∈ T.H m,
    P.part s m g u = if (L.w s).val g ≤ L.B then P.part s m g x else 0

variable {L s} {u v : M.D}

theorem Cut.unique (h : L.Cut s x u) (k : L.Cut s x v) : u = v :=
  P.poly_ext s (T.le _) h.1 k.1 (fun g hg => (h.2 g hg).trans (k.2 g hg).symm)

theorem Cut.zero (h : L.Cut s x 0) {g : G} (hg : g ∈ T.H m)
    (hw : (L.w s).val g ≤ L.B) : P.part s m g x = 0 := by
  have he := h.2 _ hg
  rw [P.part_zero,if_pos hw] at he
  exact he.symm

theorem integral_cut (L : Window P m) (s : Bool) (hx : L.Ready x)
    (hi : x ∈ P.ring 0 m) :
    ∃ z : GroupRing (T.H m) p, L.Cut s x (M.on (T.H m) z) := by
  obtain ⟨F,hF,hd,hcov⟩ := (L.finite_slice s hx L.B).reps
  let u := ∑ t ∈ F, P.part s m t x
  have hu : u ∈ (M.on (T.H m)).range :=
    sum_mem fun g hg => P.part_integral s (T.le _) (hF hg).1 hi
  obtain ⟨z,hz⟩ := hu
  refine ⟨z,?_⟩
  rw [hz]
  refine ⟨System.poly_sum _ _ (fun t ht => P.part_poly s t (hF ht).1 hx.1),fun g hg => ?_⟩
  by_cases he : ∃ t ∈ F, g*t⁻¹ ∈ T.N m
  · obtain ⟨t,ht,ht'⟩ := he
    have hh := hF ht
    have hv : (L.w s).val g ≤ L.B := ((L.w s).same hg hh.1 ht').trans_le hh.2.2
    rw [if_pos hv]
    exact P.sum_hit s s hd hx.1 _ ⟨_,ht,ht'⟩
  unfold u
  rw [P.sum_miss s s hx.1 g he]
  split
  · rename_i hw
    exact (Classical.byContradiction fun hn => he (hcov g ⟨hg,hn,hw⟩)).symm
  rfl

theorem Cut.add (hx : x ∈ hull M.act ⊤) (hy : y ∈ hull M.act ⊤)
    (h : L.Cut s x u) (k : L.Cut s y v) : L.Cut s (x+y) (u+v) := by
  refine ⟨h.1.add k.1,fun g hg => ?_⟩
  rw [P.part_add s m g (System.poly_global h.1) (System.poly_global k.1),
    h.2 g hg,k.2 g hg,P.part_add s m g hx hy]
  split <;> simp

theorem Cut.sub (hx : x ∈ hull M.act ⊤) (hy : y ∈ hull M.act ⊤)
    (h : L.Cut s x u) (k : L.Cut s y v) : L.Cut s (x-y) (u-v) := by
  refine ⟨by rw [sub_eq_add_neg];exact h.1.add k.1.neg,fun g hg => ?_⟩
  rw [P.part_sub s m g (System.poly_global h.1) (System.poly_global k.1),
    h.2 g hg,k.2 g hg,P.part_sub s m g hx hy]
  split <;> simp

end Window

end Parafree.Fractions
