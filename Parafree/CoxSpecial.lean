module

public import Parafree.CoxMarking
public import Parafree.SpecialDescent
import Lean.Elab.Tactic.Omega

/-!
# Integrating weights towards the identity
-/

@[expose] public section

noncomputable section

namespace Parafree.Special.Graph.Core

open scoped Classical

universe u v

variable {S : Type u} {R : Graph S} (T : R.Core)

def stepWeight {D : Type v} (b : T.Weights D) (x : R.Cox) (i : S) : D :=
  b (T.atV x) (R.arrow x i) (T.atV (x * R.gen i))

variable {x y z p : R.Cox} {i j : S} {X Y Z : T.V} {d e : Dir S}

variable {D : Type v} [Group D] {b : T.Weights D}

theorem step_weight_back (hb : Flat T.space b) (hx : x ∈ T.body)
    (hi : x*R.gen i ∈ T.body) :
    T.stepWeight b x i * T.stepWeight b (x*R.gen i) i = 1 := by
  rw [stepWeight,stepWeight,R.arrow_back,mul_assoc x,R.gen_mul,mul_one]
  exact hb.reverse (T.proj_step hx hi)

theorem step_weight_square (hb : Flat T.space b) (hx : x ∈ T.body)
    (h : R.adj i j) (hl : x*R.gen i*R.gen j ∈ T.body) :
    T.stepWeight b x i * T.stepWeight b (x*R.gen i) j =
    T.stepWeight b x j * T.stepWeight b (x*R.gen j) i := by
  have he : x*R.gen j*R.gen i = x*R.gen i*R.gen j := by rw [mul_assoc,← R.swap h,← mul_assoc]
  have hl' : x*R.gen j*R.gen i ∈ T.body := he.symm ▸ hl
  have h₁ := T.opposite hx hl' (R.sym h)
  have h₂ := T.opposite hx hl h
  have hi := T.proj_step h₁ hl
  have hj := T.proj_step h₂ hl'
  rw [R.arrow_side _ h] at hi
  rw [R.arrow_side _ (R.sym h),he] at hj
  rw [stepWeight,stepWeight,stepWeight,stepWeight,he,R.arrow_side _ h,R.arrow_side _ (R.sym h)]
  exact hb.square (T.proj_step hx h₁) hi h (T.proj_step hx h₂) hj

theorem descent (hx : x ≠ 1) : ∃ a : S, R.wall x a ∈ R.cuts x 1 := by
  have he : ∃ k, k ∈ R.cuts x 1 := by
    by_contra hn
    exact hx (cuts_ext fun w => of_not_not fun h => hn ⟨w,h⟩)
  obtain ⟨k,hk⟩ := he
  obtain ⟨i,hi,_⟩ := common_step hk hk
  exact ⟨i,hi⟩

theorem descents (hi : R.wall x i ∈ R.cuts x 1) (hj : R.wall x j ∈ R.cuts x 1)
    (hn : i ≠ j) : R.adj i j := by
  have he : R.wall x i ≠ R.wall x j := fun e => hn (congrArg Wall.lab e)
  have ha := (R.side_away _ _ he).symm
  have hb := (R.side_away _ _ he.symm).symm
  have hc : R.wall x i ∈ R.cuts (x * R.gen j) 1 := fun e => hi (hb.trans e)
  have hd : R.side (x*R.gen j) (R.wall x j) = R.side 1 (R.wall x j) :=
    bit (Ne.symm (cuts_incident _ _)) (Ne.symm hj)
  exact crossing (cuts_incident x i) hc ha hd (cuts_incident x j)

theorem descent_next (hi : R.wall x i ∈ R.cuts x 1) (he : R.adj i j) :
    R.wall (x*R.gen j) i ∈ R.cuts (x*R.gen j) 1 := by
  rw [R.wall_swap _ (R.sym he),R.mem_cuts,
    R.side_away x j (show R.wall x j ≠ R.wall x i from fun h =>
      R.loopless i ((show j = i from congrArg Wall.lab h) ▸ he))]
  exact hi

theorem down_mem (hx : x ∈ T.body) (hi : R.wall x i ∈ R.cuts x 1) :
    x*R.gen i ∈ T.body := T.solid hx T.one (step_bet hi)

def integrate (b : T.Weights D) : ℕ → R.Cox → D
  | 0,_ => 1
  | n+1,x =>
    if h : x = 1 then 1 else
      let i := (descent h).choose
      integrate b n (x*R.gen i) * (T.stepWeight b x i)⁻¹

def pot (b : T.Weights D) (x : R.Cox) := T.integrate b (R.gap x 1) x

theorem pot_one (b : T.Weights D) : T.pot b 1 = 1 := by rw [pot,R.gap_self,integrate]

end Parafree.Special.Graph.Core

end

/-!
## Path independence along arbitrary edges
-/

noncomputable section

namespace Parafree.Special.Graph.Core

open scoped Classical

universe u v

variable {S : Type u} {R : Graph S} (T : R.Core)

variable {x y z p : R.Cox} {i j : S} {X Y Z : T.V} {d e : Dir S}

variable {D : Type v} [Group D] {b : T.Weights D}


theorem chosen (b : T.Weights D) (hx : x ≠ 1) :
    T.pot b x * T.stepWeight b x (descent hx).choose =
      T.pot b (x * R.gen (descent hx).choose) := by
  rw [pot,step_down (descent hx).choose_spec,integrate,dif_neg hx]
  exact inv_mul_cancel_right _ _

theorem integral_down (hb : Flat T.space b) (hx : x ∈ T.body)
    (hi : R.wall x i ∈ R.cuts x 1) :
    T.pot b x * T.stepWeight b x i = T.pot b (x * R.gen i) := by
  induction n : R.gap x 1 using Nat.strong_induction_on generalizing x i with
  | h n ih =>
    have hn : x ≠ 1 := fun e => hi (congrArg (fun z => R.side z (R.wall x i)) e)
    let j := (descent hn).choose
    have hj : R.wall x j ∈ R.cuts x 1 := (descent hn).choose_spec
    have hv : T.pot b x * T.stepWeight b x j = T.pot b (x * R.gen j) :=
      T.chosen b hn
    by_cases h : i = j
    · exact h.symm ▸ hv
    have he := descents hi hj h
    have hm := T.down_mem hx hi
    have hk := T.down_mem hx hj
    have hm' := descent_next hj (R.sym he)
    have hk' := descent_next hi he
    have hi' := step_down hi
    have hj' := step_down hj
    have hui := ih (R.gap (x*R.gen i) 1) (by omega) hm hm' rfl
    have huj := ih (R.gap (x*R.gen j) 1) (by omega) hk hk' rfl
    apply mul_right_cancel (b := T.stepWeight b (x*R.gen i) j)
    rw [hui,mul_assoc,T.step_weight_square hb hx he (T.down_mem hm hm'),
        ← mul_assoc,hv,huj,mul_assoc x,← R.swap he,← mul_assoc]

theorem integral (hb : Flat T.space b) (hx : x ∈ T.body)
    (hy : x*R.gen i ∈ T.body) :
    T.pot b x * T.stepWeight b x i = T.pot b (x * R.gen i) := by
  by_cases h : R.wall x i ∈ R.cuts x 1
  · exact T.integral_down hb hx h
  have hh : R.wall (x*R.gen i) i ∈ R.cuts (x*R.gen i) 1 := by
    rw [R.wall_back]
    exact fun e => h (fun k => cuts_incident x i (k.trans e.symm))
  have hr := T.integral_down hb hy hh
  rw [mul_assoc x,R.gen_mul,mul_one] at hr
  apply mul_right_cancel (b := T.stepWeight b (x*R.gen i) i)
  rw [mul_assoc,T.step_weight_back hb hx hy,mul_one,hr]

end Parafree.Special.Graph.Core

end

/-!
## Projection of paths and lifting formula
-/

noncomputable section

namespace Parafree.Special.Graph.Core

open scoped Classical

universe u v

variable {S : Type u} {R : Graph S} (T : R.Core)

variable {x y z p : R.Cox} {i j : S} {X Y Z : T.V} {d e : Dir S}

variable {D : Type v} [Group D] {b : T.Weights D}


theorem reaches (hx : x ∈ T.body) :
    ∃ (g : T.H) (n : ℕ), Walk T.space T.mark T.mark T.root (T.atV x) g g n ∧
        g.val * T.rep (T.atV x) = x := by
  induction n : R.gap x 1 using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : x = 1
    · rw [hn,T.proj_root]
      exact ⟨1,0,.nil _,by rw [T.rep_root,Subgroup.coe_one,one_mul]⟩
    obtain ⟨i,hi⟩ := descent hn
    have hh := step_down hi
    have hm := T.down_mem hx hi
    obtain ⟨g,k,w,hg⟩ := ih (R.gap (x*R.gen i) 1) (by omega) hm rfl
    have he := T.space.reverse (T.proj_step hx hm)
    have w' : Walk T.space T.mark T.mark (T.atV (x*R.gen i)) (T.atV x)
        (T.mark (T.atV (x*R.gen i)) (flip (R.arrow x i)) (T.atV x))
        (T.mark (T.atV (x*R.gen i)) (flip (R.arrow x i)) (T.atV x)) 1 := by
      simpa only [mul_one] using (Walk.cons he
        (Walk.nil (C := T.space) (a := T.mark) (b := T.mark) (T.atV x)))
    refine ⟨_,_,w.append w',?_⟩
    rw [Subgroup.coe_mul,T.mark_val he,flip_fst,mul_assoc g.val,
      inv_mul_cancel_right,← mul_assoc,hg]
    change x * R.gen i * R.gen i = x
    rw [mul_assoc,R.gen_mul,mul_one]

theorem connected (X : T.V) :
    ∃ g n, Walk T.space T.mark T.mark T.root X g g n := by
  obtain ⟨g,n,w,_⟩ := T.reaches (T.rep_mem X)
  rw [T.at_seat (T.rep_seat X)] at w
  exact ⟨g,n,w⟩

theorem generates (g : T.H) :
    ∃ n, Walk T.space T.mark T.mark T.root T.root g g n := by
  obtain ⟨a,n,w,ha⟩ := T.reaches (x := g.val) (subset_hull _ g.property)
  have he : T.atV g.val = T.root := T.at_seat (X := T.root)
    (T.seat_eq.mpr (by rw [inv_one,mul_one];exact g.property))
  rw [he,T.rep_root,mul_one] at ha
  rw [he,show a = g from Subtype.ext ha] at w
  exact ⟨n,w⟩

theorem shift_seat (g : T.H) (X : T.V) : T.seat (g.val * T.rep X) = X.val := by
  refine Eq.trans ?_ (T.rep_seat X)
  rw [T.seat_eq,mul_inv_cancel_right]
  exact g.property

theorem lift_edge (g : T.H) (h : T.space.edge X d Y) :
    (g * T.mark X d Y : T.H).val * T.rep Y = g.val * T.rep X * R.gen d.1 := by
  rw [Subgroup.coe_mul,T.mark_val h,mul_assoc g.val,inv_mul_cancel_right,← mul_assoc]

theorem integral_edge (hb : Flat T.space b) (g : T.H) (h : T.space.edge X d Y) :
    T.pot b ((g * T.mark X d Y : T.H).val * T.rep Y) =
      T.pot b (g.val * T.rep X) * b X d Y := by
  have hx := T.shift_seat g X
  obtain ⟨hy,hd⟩ := (T.edge_at hx).mp h
  have h₁ := T.integral hb (T.lift_seat hx) (T.lift_seat hy)
  rw [stepWeight,T.at_seat hx,T.at_seat hy,hd] at h₁
  rw [T.lift_edge g h,h₁]

theorem lift_walk (hb : Flat T.space b) (g : T.H) {c : T.H} {k : D} {n : ℕ}
    (w : Walk T.space T.mark b X Y c k n) :
    T.pot b ((g*c : T.H).val * T.rep Y) = T.pot b (g.val * T.rep X) * k := by
  induction w generalizing g with
  | nil => rw [mul_one,mul_one]
  | cons h _ ih => rw [← mul_assoc,ih,T.integral_edge hb g h,mul_assoc]

theorem lift_loop (hb : Flat T.space b) {g : T.H} {k : D} {n : ℕ}
    (w : Walk T.space T.mark b T.root T.root g k n) :
    T.pot b g.val = k := by
  simpa only [one_mul,T.rep_root,mul_one,Subgroup.coe_one,T.pot_one] using
    T.lift_walk hb 1 w

end Parafree.Special.Graph.Core

end

/-!
## The marked compact special model
-/

noncomputable section

namespace Parafree.Special.Graph.Core

open scoped Classical

universe u v

variable {S : Type u} {R : Graph S} (T : R.Core)

variable {x y z p : R.Cox} {i j : S} {X Y Z : T.V} {d e : Dir S}

variable {D : Type v} [Group D] {b : T.Weights D}


theorem pot_mul (hb : Flat T.space b) (g h : T.H) :
    T.pot b (g*h : T.H).val = T.pot b g.val * T.pot b h.val := by
  obtain ⟨_,w⟩ := T.generates g
  obtain ⟨_,u⟩ := T.generates h
  obtain ⟨_,w'⟩ := w.changeWeights b
  obtain ⟨_,u'⟩ := u.changeWeights b
  rw [T.lift_loop hb w',T.lift_loop hb u']
  exact T.lift_loop hb (w'.append u')

def model : Model T.H S T.V where
  space := T.space
  root := T.root
  mark := T.mark
  flat := T.mark_flat
  connected := T.connected
  generates := T.generates
  universal := by
    intro D _ b hb
    let f : T.H →* D :=
      { toFun := fun g => T.pot b g.val
        map_one' := T.pot_one b
        map_mul' := T.pot_mul hb }
    exact ⟨f,fun w => T.lift_loop hb w⟩

theorem compact_special [Finite S] {n : ℕ} (h : R.QC (T.H : Set R.Cox) n) :
    CompactSpecial T.H :=
  ⟨S,T.V,inferInstance,T.finite h,⟨T.model⟩⟩

end Parafree.Special.Graph.Core

end

/-!
## Quasiconvex subgroups of right-angled Coxeter groups
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)


variable {R} {G : Type u} [Group G] {K : Type v} [Group K] [Finite K]

theorem near_kernel (f : G →* R.Cox) (q : G →* K) :
    ∃ n, ∀ a ∈ f.range, R.Near ((f.comp q.ker.subtype).range : Set R.Cox) n a := by
  choose t ht using (show ∀ z : q.range, ∃ x, q x = z.val from fun z => z.property)
  obtain ⟨n,hn⟩ := uniform (fun z => R.gap (f (t z)) 1)
  refine ⟨n,?_⟩
  rintro _ ⟨g,rfl⟩
  let z : q.range := ⟨q g,g,rfl⟩
  let u := t z
  have he : q u = q g := ht z
  have hi : g*u⁻¹ ∈ q.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  refine ⟨f (g*u⁻¹),⟨⟨_,hi⟩,rfl⟩,?_⟩
  have hh := (gap_left (f (g*u⁻¹)) (f u) 1).le.trans (hn z)
  rwa [← map_mul,inv_mul_cancel_right,mul_one] at hh

theorem qc_kernel (f : G →* R.Cox) (q : G →* K) {n : ℕ}
    (h : R.QC (f.range : Set R.Cox) n) :
    ∃ m, R.QC ((f.comp q.ker.subtype).range : Set R.Cox) m := by
  obtain ⟨l,hl⟩ := near_kernel f q
  exact ⟨0+0+n+l,h.transfer hl fun _ ⟨g,e⟩ => Near.self (show _ ∈ f.range from ⟨g.val,e⟩)⟩

theorem virtually_special [Finite S] (f : G →* R.Cox) (hi : Function.Injective f)
    {n : ℕ} (h : R.QC (f.range : Set R.Cox) n) : VirtuallyCompactSpecial G := by
  let q := R.shade.comp f
  let g := f.comp q.ker.subtype
  let T : R.Core := ⟨g.range,by
    rintro _ ⟨a,rfl⟩
    exact a.property⟩
  have hgi : Function.Injective g := hi.comp q.ker.subtype_injective
  obtain ⟨_,hh⟩ := qc_kernel f q h
  exact ⟨q.ker,inferInstance,(T.compact_special hh).of_equiv (MonoidHom.ofInjective hgi).symm⟩

end Parafree.Special.Graph

end
