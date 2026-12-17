module

public import Parafree.CosetProjection
import Lean.Elab.Tactic.Omega

/-!
# Integral values, covariance and separation by all cosets
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

namespace System

variable (P : System T M) {i j m : ℕ} {x y : M.D}

variable (s : Bool)

theorem part_poly (g : G) {H : Subgroup G} (hg : g ∈ H) (hx : x ∈ hull M.act ⊤) :
    Poly M.act (T.N m) H (P.part s m g x) :=
  .single hg (P.trace_mem s m (mul_mem hx (act_all _ _)))

theorem part_integral {H : Subgroup G} (h : T.N m ≤ H) {g : G}
    (hg : g ∈ H) (hx : x ∈ P.ring 0 m) :
    P.part s m g x ∈ (M.on H).range := by
  have ha (t : G) : M.act t ∈ P.ring 0 m :=
    P.ring_act m (by rw [T.start];exact Subgroup.mem_top t)
  have he := P.mem_base.mp (P.trace_integral s m 0 (mul_mem hx (ha g⁻¹)))
  exact (M.on_iff P.prime H).mpr ((he.right g).mono (by
    rintro _ ⟨t,ht,rfl⟩
    exact H.mul_mem (h ht) hg))

theorem part_rscalar (g : G) (hx : x ∈ hull M.act ⊤) (hy : y ∈ hull M.act (T.N m)) :
    P.part s m g (x*y) = P.part s m g x*y := by
  have he : x*y*M.act g⁻¹ = x*M.act g⁻¹*conj M.act g y := by
    rw [mul_assoc,move_back,inv_inv,mul_assoc]
  rw [part,he,P.trace_mul_right s (mul_mem hx (act_all _ _)) (conj_mem g hy),
    part,mul_assoc,mul_assoc,← move_across]

theorem detect (m : ℕ) (hx : x ∈ hull M.act ⊤) (hn : x ≠ 0) :
    ∃ g, P.part s m g x ≠ 0 := by
  induction m with
  | zero =>
    exact ⟨1,(P.part_ne _ _ _).mpr (by rw [inv_one,map_one,mul_one,trace];exact hn)⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨g,hg,hne⟩ := (P.axis m s).has_component
      (P.trace_mem s m (mul_mem hx (act_all _ _))) ((P.part_ne _ _ _).mp ht)
    refine ⟨g*t,(P.part_ne _ _ _).mpr ?_⟩
    rw [trace,mul_inv_rev,map_mul,← mul_assoc,
      P.trace_mul_right s (mul_mem hx (act_all _ _)) (in_hull ((T.N m).inv_mem hg))]
    exact hne

theorem persists (h : i ≤ m) (g : G) (hn : P.part s m g x ≠ 0) :
    P.trace s i (x*M.act g⁻¹) ≠ 0 := by
  have hu := (P.part_ne _ _ _).mp hn
  clear hn
  induction h with
  | refl => exact hu
  | step _ ih =>
    apply ih
    intro he
    exact hu (by rw [trace,he,Axis.take_zero])

theorem before (h : i < m) {g t : G} (hg : g*t⁻¹ ∈ T.N i)
    (hx : x ∈ hull M.act ⊤) (hn : P.part s m g x ≠ 0) :
    ((P.axis i s).exp (P.trace s i (x*M.act t⁻¹))).coeff
      ((P.axis i s).deg (g*t⁻¹)) ≠ 0 := by
  have hu := P.persists s h g hn
  have he : x*M.act g⁻¹ = x*M.act t⁻¹*M.act (g*t⁻¹)⁻¹ := by
    rw [mul_inv_rev,inv_inv,mul_assoc,← map_mul,inv_mul_cancel_left]
  rw [trace,he,P.trace_mul_right s (mul_mem hx (act_all _ _)) (in_hull ((T.N i).inv_mem hg)),
    Axis.norm_coeff _ (P.trace_mem s i (mul_mem hx (act_all _ _))) hg] at hu
  exact left_ne_zero_of_mul (by exact hu)

end System

end Parafree.Fractions
