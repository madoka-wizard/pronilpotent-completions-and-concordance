module

public import Parafree.CoxFiniteness
import Lean.Elab.Tactic.Omega

/-!
# Orienting the Coxeter graph by the parity of each generator
-/

@[expose] public section

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

def toggle : Equiv.Perm Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩

def shade : R.Cox →* (S → Equiv.Perm Bool) :=
  R.lift (fun i j => if i = j then toggle else 1)
    (by
      intro i
      funext j
      rw [Pi.mul_apply]
      split
      · exact Equiv.ext Bool.not_not
      exact one_mul _)
    (by
      intro i j _
      funext a
      rw [Pi.mul_apply,Pi.mul_apply]
      split <;> split <;> simp)

def flag (x : R.Cox) (i : S) : Bool := R.shade x i false
def arrow (x : R.Cox) (i : S) : Dir S := (i,R.flag x i)

theorem flag_back (x : R.Cox) (i : S) : R.flag (x*R.gen i) i = !(R.flag x i) := by
  have he (f : Equiv.Perm Bool) : f true = !(f false) := by
    have hh : f true ≠ f false := f.injective.ne (by decide)
    suffices ∀ b c : Bool, b ≠ c → b = !c from this _ _ hh
    decide
  rw [flag,map_mul,Pi.mul_apply,Equiv.Perm.mul_apply,shade,lift_gen,if_pos rfl]
  exact he _

theorem flag_side (x : R.Cox) {i j : S} (h : R.adj i j) :
    R.flag (x*R.gen i) j = R.flag x j := by
  have hn : i ≠ j := by rintro rfl; exact R.loopless _ h
  rw [flag,map_mul,Pi.mul_apply,Equiv.Perm.mul_apply,shade,lift_gen,if_neg hn]
  rfl

theorem arrow_back (x : R.Cox) (i : S) :
    R.arrow (x*R.gen i) i = flip (R.arrow x i) := Prod.ext rfl (R.flag_back x i)

theorem arrow_side (x : R.Cox) {i j : S} (h : R.adj i j) :
    R.arrow (x*R.gen i) j = R.arrow x j := Prod.ext rfl (R.flag_side x h)

theorem arrow_move {t : R.Cox} (h : R.shade t = 1) (x : R.Cox) (i : S) :
    R.arrow (t*x) i = R.arrow x i := by
  rw [arrow,flag,map_mul,h,one_mul]; rfl

@[simp] theorem arrow_fst (x : R.Cox) (i : S) : (R.arrow x i).1 = i := rfl

end Parafree.Special.Graph

end

/-!
## The finite quotient of the convex hull
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

structure Core where
  H : Subgroup R.Cox
  even : ∀ a ∈ H, R.shade a = 1

variable {R} (T : R.Core)

namespace Core

def seat (x : R.Cox) : R.Cox ⧸ T.H := QuotientGroup.mk x⁻¹
def body := R.hull (T.H : Set R.Cox)
abbrev V := ↥(T.seat '' T.body)

theorem one : 1 ∈ T.body := subset_hull _ T.H.one_mem

def root : T.V := ⟨T.seat 1,1,T.one,rfl⟩

theorem finite [Finite S] {n : ℕ} (h : R.QC (T.H : Set R.Cox) n) : Finite T.V := by
  apply Set.finite_coe_iff.mpr
  apply ((finite_ball (1 : R.Cox) (Nat.card S * n)).image T.seat).subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha,hh⟩ := h.hull_near ⟨1,T.H.one_mem⟩ hx
  refine ⟨a⁻¹*x,mem_ball.mpr ?_,?_⟩
  · rw [R.gap_comm]
    simpa only [inv_mul_cancel] using (gap_left a⁻¹ x a).le.trans hh
  rw [seat,seat,QuotientGroup.eq,inv_inv,mul_assoc,mul_inv_cancel,mul_one]
  exact T.H.inv_mem ha

theorem rep_exists (X : T.V) : ∃ x ∈ T.body, T.seat x = X.val := X.property

def rep (X : T.V) := if X = T.root then (1 : R.Cox) else (T.rep_exists X).choose

theorem rep_root : T.rep T.root = 1 := if_pos rfl

theorem rep_mem (X : T.V) : T.rep X ∈ T.body := by
  rw [rep]
  split
  · exact T.one
  exact (T.rep_exists X).choose_spec.1

theorem rep_seat (X : T.V) : T.seat (T.rep X) = X.val := by
  rw [rep]
  split
  · subst X; rfl
  exact (T.rep_exists X).choose_spec.2

def atV (x : R.Cox) : T.V :=
  if hx : x ∈ T.body then ⟨T.seat x,x,hx,rfl⟩ else T.root

theorem project {x : R.Cox} (hx : x ∈ T.body) : (T.atV x).val = T.seat x := by
  rw [atV,dif_pos hx]

theorem proj_root : T.atV 1 = T.root := Subtype.ext (T.project T.one)

end Core

end Parafree.Special.Graph

end

/-!
## Edges of the parity cover and their lifts
-/

noncomputable section

namespace Parafree.Special.Graph.Core

open scoped Classical

universe u v

variable {S : Type u} {R : Graph S} (T : R.Core)

def edge (X : T.V) (d : Dir S) (Y : T.V) : Prop :=
  T.seat (T.rep X * R.gen d.1) = Y.val ∧ R.arrow (T.rep X) d.1 = d

variable {x y z p : R.Cox} {i j : S} {X Y Z : T.V} {d e : Dir S}

theorem seat_eq : T.seat x = T.seat y ↔ x*y⁻¹ ∈ T.H := by
  rw [seat,seat,QuotientGroup.eq,inv_inv]

theorem move_seat (h : T.seat x = T.seat y) (z : R.Cox) :
    T.seat (x*z) = T.seat (y*z) := by
  rw [T.seat_eq,mul_inv_rev,mul_assoc,mul_inv_cancel_left]
  exact T.seat_eq.mp h

theorem move_arrow (h : T.seat x = T.seat y) (i : S) :
    R.arrow x i = R.arrow y i := by
  simpa only [inv_mul_cancel_right] using R.arrow_move (T.even _ (T.seat_eq.mp h)) y i

theorem solid : R.Solid T.body := solid_hull _

theorem move_mem (h : T.seat x = T.seat y) (hy : y ∈ T.body) : x ∈ T.body := by
  have h' := hull_shift (A := (T.H : Set R.Cox)) hy (x*y⁻¹)
    (fun _ hz => T.H.mul_mem (T.seat_eq.mp h) hz)
  rwa [inv_mul_cancel_right] at h'

theorem lift_seat (hx : T.seat x = X.val) : x ∈ T.body :=
  T.move_mem (hx.trans (T.rep_seat X).symm) (T.rep_mem X)

theorem at_seat (hx : T.seat x = X.val) : T.atV x = X :=
  Subtype.ext ((T.project (T.lift_seat hx)).trans hx)

theorem edge_at (hx : T.seat x = X.val) :
    T.edge X d Y ↔ T.seat (x*R.gen d.1) = Y.val ∧ R.arrow x d.1 = d := by
  have he := hx.trans (T.rep_seat X).symm
  rw [T.move_seat he,T.move_arrow he]
  rfl

theorem project_edge (hx : x ∈ T.body) (hi : x*R.gen i ∈ T.body) :
    T.edge (T.atV x) (R.arrow x i) (T.atV (x*R.gen i)) :=
  (T.edge_at (T.project hx).symm).mpr ⟨(T.project hi).symm,rfl⟩

theorem reverse (h : T.edge X d Y) : T.edge Y (flip d) X := by
  rw [T.edge_at h.1,flip_fst,mul_assoc,R.gen_mul,mul_one,T.rep_seat,
    R.arrow_back,h.2]
  exact ⟨rfl,rfl⟩

theorem unique (h : T.edge X d Y) (k : T.edge X d Z) : Y = Z :=
  Subtype.ext (h.1.symm.trans k.1)

end Parafree.Special.Graph.Core

end

/-!
## The local square condition on the quotient
-/

noncomputable section

namespace Parafree.Special.Graph.Core

open scoped Classical

universe u v

variable {S : Type u} {R : Graph S} (T : R.Core)

variable {x y z p : R.Cox} {i j : S} {X Y Z : T.V} {d e : Dir S}

theorem opposite (hx : x ∈ T.body) (he : x*R.gen i*R.gen j ∈ T.body) (h : R.adj i j) :
    x*R.gen j ∈ T.body := by
  have hn : j ≠ i := by rintro rfl; exact R.loopless _ h
  have hg := geo_nodup (R := R) x (show ([j]++[i]).Nodup by simp [hn])
  apply T.solid hx he
  simpa only [R.read_append,R.read_single,mul_assoc,R.swap h] using hg.bet

theorem square (h : T.edge X d Y) (k : T.edge Y e Z) (he : R.adj d.1 e.1) :
    ∃ V, T.edge X e V ∧ T.edge V d Z := by
  obtain ⟨hl,ha⟩ := (T.edge_at h.1).mp k
  have hh := T.opposite (T.rep_mem X) (T.lift_seat hl) he
  have hv := (T.project hh).symm
  refine ⟨_,⟨hv,?_⟩,(T.edge_at hv).mpr ⟨?_,?_⟩⟩
  · rw [R.arrow_side _ he] at ha
    exact ha
  · rw [mul_assoc,← R.swap he,← mul_assoc]
    exact hl
  rw [R.arrow_side _ (R.sym he)]
  exact h.2

def space : Complex S T.V where
  graph := R
  edge := T.edge
  reverse := fun h => T.reverse h
  unique := fun h k => T.unique h k
  square := fun h k he => T.square h k he

abbrev Weights (D : Type v) := Weight S T.V D

theorem proj_step (hx : x ∈ T.body) (hi : x*R.gen i ∈ T.body) :
    T.space.edge (T.atV x) (R.arrow x i) (T.atV (x*R.gen i)) := T.project_edge hx hi

end Parafree.Special.Graph.Core

end

/-!
## The fundamental group marking on the finite core
-/

noncomputable section

namespace Parafree.Special.Graph.Core

open scoped Classical

universe u v

variable {S : Type u} {R : Graph S} (T : R.Core)

def mark : T.Weights T.H := fun X d Y =>
  if h : T.edge X d Y then
    ⟨T.rep X * R.gen d.1 * (T.rep Y)⁻¹,T.seat_eq.mp (h.1.trans (T.rep_seat Y).symm)⟩
  else 1

variable {x y z p : R.Cox} {i j : S} {X Y Z : T.V} {d e : Dir S}

theorem mark_val (h : T.space.edge X d Y) :
    (T.mark X d Y).val = T.rep X * R.gen d.1 * (T.rep Y)⁻¹ := by
  rw [mark,dif_pos (show T.edge X d Y from h)]

theorem pair_mark (h : T.space.edge X d Y) (k : T.space.edge Y e Z) :
    (T.mark X d Y * T.mark Y e Z : T.H).val =
      T.rep X * (R.gen d.1 * R.gen e.1) * (T.rep Z)⁻¹ := by
  rw [Subgroup.coe_mul,T.mark_val h,T.mark_val k]
  simp only [mul_assoc,inv_mul_cancel_left]

theorem mark_flat : Flat T.space T.mark where
  reverse := by
    intro X d Y h
    apply Subtype.ext
    rw [T.pair_mark h (T.space.reverse h),flip_fst,R.gen_mul,mul_one,mul_inv_cancel]
    rfl
  square := by
    intro X d Y e Z V h k he h' k'
    apply Subtype.ext
    rw [T.pair_mark h k,T.pair_mark h' k',R.swap he]

theorem mark_step (hx : x ∈ T.body) (hi : x*R.gen i ∈ T.body) :
    (T.mark (T.atV x) (R.arrow x i) (T.atV (x*R.gen i))).val =
      T.rep (T.atV x) * R.gen i * (T.rep (T.atV (x*R.gen i)))⁻¹ :=
  T.mark_val (T.proj_step hx hi)

end Parafree.Special.Graph.Core

end
