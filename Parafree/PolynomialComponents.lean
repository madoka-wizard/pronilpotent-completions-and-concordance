module

public import Parafree.ProjectionMinimum
public import Parafree.FiniteClasses
import Lean.Elab.Tactic.Omega

/-!
# Finite and sign-independent components of a crossed polynomial
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

namespace System

variable (P : System T M) {i j m : ℕ} {x y : M.D}

variable (s : Bool)

variable {H : Subgroup G} {g t : G}

theorem part_sub (m : ℕ) (g : G) (hx : x ∈ hull M.act ⊤) (hy : y ∈ hull M.act ⊤) :
    P.part s m g (x-y) = P.part s m g x - P.part s m g y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← P.part_add s m g (sub_mem hx hy) hy,sub_add_cancel]

theorem parts_ext (m : ℕ) (hx : x ∈ hull M.act ⊤) (hy : y ∈ hull M.act ⊤)
    (he : ∀ g, P.part s m g x = P.part s m g y) : x = y := by
  by_contra hn
  obtain ⟨g,hg⟩ := P.detect s m (sub_mem hx hy) (sub_ne_zero.mpr hn)
  exact hg (by rw [P.part_sub s m g hx hy,he,sub_self])

theorem part_sum {I : Type*} (m : ℕ) (g : G) (F : Finset I) (f : I → M.D)
    (hf : ∀ t ∈ F, f t ∈ hull M.act ⊤) :
    P.part s m g (∑ t ∈ F, f t) = ∑ t ∈ F, P.part s m g (f t) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert t F ht ih =>
    have hh := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ht,Finset.sum_insert ht,
      P.part_add s m g (hf _ (Finset.mem_insert_self _ _)) (sum_mem hh),ih hh]

theorem poly_global (h : Poly M.act (T.N m) H x) : x ∈ hull M.act ⊤ :=
  (h.mono le_top).mem_hull le_top

theorem poly_sign (r : Bool) (g : G) (h : Poly M.act (T.N m) H x) :
    P.part s m g x = P.part r m g x := by
  induction h with
  | zero => rw [part_zero,part_zero]
  | single ht ha => rw [P.part_scalar s g (act_all _ _) ha,
      P.part_scalar r g (act_all _ _) ha,part_act,part_act]
  | add h k h₁ h₂ =>
    rw [P.part_add s m g (poly_global h) (poly_global k),
      P.part_add r m g (poly_global h) (poly_global k),h₁,h₂]

theorem part_out (hN : T.N m ≤ H) (hg : g ∉ H) (h : Poly M.act (T.N m) H x) :
    P.part s m g x = 0 := by
  induction h with
  | zero => rw [part_zero]
  | @single t a ht ha =>
    have hn : t*g⁻¹ ∉ T.N m :=
      fun he => hg (H.inv_mem_iff.mp ((H.mul_mem_cancel_left ht).mp (hN he)))
    rw [P.part_scalar s g (act_all _ _) ha,part_act,if_neg hn,mul_zero]
  | add h k h₁ h₂ => rw [P.part_add s m g (poly_global h) (poly_global k),h₁,h₂,add_zero]

theorem poly_ext (hN : T.N m ≤ H) (hx : Poly M.act (T.N m) H x)
    (hy : Poly M.act (T.N m) H y) (he : ∀ g ∈ H, P.part s m g x = P.part s m g y) :
    x = y := by
  apply P.parts_ext s m (poly_global hx) (poly_global hy)
  intro g
  by_cases hg : g ∈ H
  · exact he g hg
  rw [P.part_out s hN hg hx,P.part_out s hN hg hy]

def locus (m : ℕ) (x : M.D) : Set G := {g | P.part s m g x ≠ 0}

theorem few_poly (hx : Poly M.act (T.N m) H x) : Few (T.N m) (P.locus s m x) := by
  induction hx with
  | zero => exact Few.empty.subset fun g h => False.elim (h (P.part_zero s m g))
  | @single t a ht ha =>
    refine (Few.single t).subset ?_
    intro g hg
    by_contra hn
    change t * g⁻¹ ∉ T.N m at hn
    exact hg (by rw [P.part_scalar s g (act_all _ _) ha,P.part_act,if_neg hn,mul_zero])
  | add h k h₁ h₂ =>
    refine (h₁.union h₂).subset ?_
    intro g hg
    change P.part s m g _ ≠ 0 ∨ P.part s m g _ ≠ 0
    by_contra! hboth
    apply hg
    rw [P.part_add s m g (poly_global h) (poly_global k),hboth.1,hboth.2,add_zero]

end System

end Parafree.Fractions
