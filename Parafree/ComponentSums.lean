module

public import Parafree.PolynomialComponents
import Lean.Elab.Tactic.Omega

/-!
# Finite sums of distinct components and recovery of a polynomial
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

namespace System

variable (P : System T M) {i j m : ℕ} {x y : M.D}

variable (s : Bool)

variable {H : Subgroup G} {F : Finset G}

theorem poly_sum {I : Type*} (S : Finset I) (f : I → M.D)
    (hf : ∀ t ∈ S, Poly M.act (T.N m) H (f t)) :
    Poly M.act (T.N m) H (∑ t ∈ S, f t) :=
  sum_mem (S := polynomials M.act (T.N m) H) hf

theorem part_global (m : ℕ) (g : G) (hx : x ∈ hull M.act ⊤) :
    P.part s m g x ∈ hull M.act ⊤ :=
  poly_global (P.part_poly s g (Subgroup.mem_top _) hx)

open scoped Classical in
theorem part_part (r : Bool) (m : ℕ) (g t : G) (hx : x ∈ hull M.act ⊤) :
    P.part s m g (P.part r m t x) =
      if t*g⁻¹ ∈ T.N m then P.part r m t x else 0 := by
  unfold part
  have he := P.part_scalar s g (act_all M.act t)
    (P.trace_mem r m (mul_mem hx (act_all M.act (t⁻¹))))
  rw [P.part_act] at he
  rw [mul_ite,mul_zero] at he
  exact he

theorem sum_hit (r : Bool) (hd : Apart (T.N m) F) (hx : x ∈ hull M.act ⊤)
    (g : G) (hh : ∃ t ∈ F, g*t⁻¹ ∈ T.N m) :
    P.part s m g (∑ t ∈ F, P.part r m t x) = P.part r m g x := by
  obtain ⟨t,ht,he⟩ := hh
  have he' : t*g⁻¹ ∈ T.N m := (same_class _ _ _).mpr ((same_class _ _ _).mp he).symm
  rw [P.part_sum s m g _ _ (fun j _ => P.part_global r m j hx),
    Finset.sum_eq_single_of_mem _ ht]
  · rw [P.part_part s r m g t hx,if_pos he',P.part_same r he' hx]
  intro j hj hne
  have hn : j*g⁻¹ ∉ T.N m := fun hjg => hne (hd _ hj _ ht
    ((same_class _ _ _).mpr (((same_class _ _ _).mp hjg).trans ((same_class _ _ _).mp he))))
  rw [P.part_part s r m g j hx,if_neg hn]

theorem sum_miss (r : Bool) (hx : x ∈ hull M.act ⊤)
    (g : G) (hh : ¬∃ t ∈ F, g*t⁻¹ ∈ T.N m) :
    P.part s m g (∑ t ∈ F, P.part r m t x) = 0 := by
  rw [P.part_sum s m g _ _ (fun j _ => P.part_global r m j hx)]
  apply Finset.sum_eq_zero
  intro t ht
  have hn : t*g⁻¹ ∉ T.N m := fun h => hh ⟨t,ht,
    (same_class _ _ _).mpr ((same_class _ _ _).mp h).symm⟩
  rw [P.part_part s r m g t hx,if_neg hn]

theorem finite_sum (hN : T.N m ≤ H) (hx : Poly M.act (T.N m) H x) :
    ∃ F : Finset G, (F : Set G) ⊆ H ∧ Apart (T.N m) F ∧
      (∀ t ∈ F, P.part s m t x ≠ 0) ∧ x = ∑ t ∈ F, P.part s m t x := by
  obtain ⟨F,hF,hd,hcov⟩ := (P.few_poly s hx).reps
  have hm := poly_global hx
  have hsub : (F : Set G) ⊆ H := by
    intro g hg
    by_contra hn
    exact hF hg (P.part_out s hN hn hx)
  refine ⟨F,hsub,hd,fun _ ht => hF ht,?_⟩
  apply P.parts_ext s m hm (sum_mem fun t _ => P.part_global s m t hm)
  intro g
  by_cases hh : ∃ t ∈ F, g*t⁻¹ ∈ T.N m
  · exact (P.sum_hit s s hd hm _ hh).symm
  rw [P.sum_miss s s hm _ hh]
  exact Classical.byContradiction fun h => hh (hcov g h)

end System

end Parafree.Fractions
