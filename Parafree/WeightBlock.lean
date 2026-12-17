module

public import Parafree.WeightAxis
import Lean.Elab.Tactic.Omega

/-!
# Grouping an expansion by signed integer degree
-/

@[expose] public section

noncomputable section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} {L : Window P m} {A : Family M.act} {x y : M.D}

namespace Window

variable (L : Window P m) (s : Bool)

open HahnSeries

attribute [local instance] Skew.division

def block (x : M.D) (n : ℤ) := ((L.axis s).exp x).coeff n

abbrev core (_L : Window P m) (x : M.D) := Independent.proj M.act (T.H m) x

theorem core_mem (hx : x ∈ hull M.act ⊤) :
    L.core x ∈ hull M.act (T.H m) := Independent.proj_mem _ hx

theorem core_add (hx : x ∈ hull M.act ⊤) (hy : y ∈ hull M.act ⊤) :
    L.core (x+y) = L.core x + L.core y := L.independent.proj_add hx hy

theorem axis_mem (hx : x ∈ hull M.act (T.H m)) : x ∈ hull L.restricted ⊤ := by
  rwa [full_field]

theorem axis_scalar (hx : x ∈ hull M.act L.W.kernel) :
    x ∈ hull L.restricted L.W.char.ker := by rwa [kernel_field]

theorem block_add (n : ℤ) (hx : x ∈ hull M.act (T.H m)) (hy : y ∈ hull M.act (T.H m)) :
    L.block s (x+y) n = L.block s x n + L.block s y n := by
  rw [block,(L.axis s).add (L.axis_mem hx) (L.axis_mem hy),coeff_add]
  rfl

theorem block_scalar (n : ℤ) (hx : x ∈ hull M.act (T.H m)) (hy : y ∈ hull M.act L.W.kernel) :
    L.block s (y*x) n = y*L.block s x n := by
  rw [block,(L.axis s).mul (L.axis_mem (hull_mono L.W.kernel_le hy)) (L.axis_mem hx),
    (L.axis s).scalar (L.axis_scalar hy),coeff_single_mul,sub_zero]
  rfl

theorem block_zero (n : ℤ) : L.block s 0 n = 0 := by rw [block,Axis.zero,coeff_zero]

theorem block_below (x : M.D) :
    ∃ b : ℤ, ∀ n < b, L.block s x n = 0 :=
  ⟨((L.axis s).exp x).order,fun _ hn => Classical.byContradiction fun h =>
    (not_le_of_gt hn) (order_le_of_coeff_ne_zero h)⟩

theorem block_injective {x : M.D} (hx : x ∈ hull M.act (T.H m))
    (h : ∀ n, L.block s x n = 0) : x = 0 := by
  apply ((L.axis s).zero_iff (L.axis_mem hx)).mp
  ext n
  exact h n

theorem series_term {a : G} (ha : a ∈ T.H m) (hx : x ∈ hull M.act (T.N m)) :
    (L.axis s).exp (x*M.act a) = single ((L.w s).val a) (x*M.act a) :=
  (L.axis s).term (g := ⟨a,ha⟩) (Subgroup.mem_top _) (L.axis_scalar (hull_mono L.W.le_kernel hx))

theorem block_term {a : G} (ha : a ∈ T.H m) (hx : x ∈ hull M.act (T.N m)) (n : ℤ) :
    L.block s (x*M.act a) n = if (L.w s).val a = n then x*M.act a else 0 := by
  rw [block,L.series_term s ha hx,coeff_single]
  simp [eq_comm]

theorem series_part {a : G} (ha : a ∈ T.H m) (hx : x ∈ hull M.act ⊤) :
    (L.axis s).exp (P.part false m a x) =
      single ((L.w s).val a) (P.part false m a x) :=
  L.series_term s ha (P.trace_mem false m (mul_mem hx (System.act_all _ _)))

theorem block_right {a : G} (ha : a ∈ T.H m)
    (hx : x ∈ hull M.act (T.H m)) (hy : y ∈ hull M.act ⊤) (n : ℤ) :
    L.block s (x*P.part false m a y) n =
      L.block s x (n-(L.w s).val a) * P.part false m a y := by
  have hp := (P.part_poly false a ha hy).mem_hull (T.le _)
  rw [block,(L.axis s).mul (L.axis_mem hx) (L.axis_mem hp),
    L.series_part s ha hy,coeff_mul_single]
  rfl

theorem block_sum {I : Type*} (S : Finset I) (f : I → M.D)
    (h : ∀ i ∈ S, f i ∈ hull M.act (T.H m)) (n : ℤ) :
    L.block s (∑ i ∈ S, f i) n = ∑ i ∈ S, L.block s (f i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,L.block_zero]
  | @insert i S hi ih =>
    have hh : ∀ j ∈ S, f j ∈ hull M.act (T.H m) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,L.block_add s n (h i (Finset.mem_insert_self _ _))
      (sum_mem hh),ih hh]

end Window

end Parafree.Fractions
