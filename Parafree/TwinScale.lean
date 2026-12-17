module

public import Parafree.TwinColours
public import Parafree.StackReduction
public import Parafree.CoxFiniteness
import Lean.Elab.Tactic.Omega

/-!
# Two tree metrics on the same base
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


def walk (s : Bool) (l : T.P.Tape) := T.parse s (FreeGroup.mk l)
def route (s : Bool) (x y : T.P.B) : T.P.Tape := (T.code s (x⁻¹*y)).toWord
def dist (s : Bool) (x y : T.P.B) := (T.route s x y).length
def Bet (s : Bool) (x y z : T.P.B) := T.dist s x z = T.dist s x y + T.dist s y z

theorem walk_base (s : Bool) (l : T.P.Tape) :
    T.walk s l = T.coord s (T.P.read l) := rfl

theorem walk_nil (s : Bool) : T.walk s [] = 1 := (T.parse s).map_one

theorem walk_append (s : Bool) (l m : T.P.Tape) :
    T.walk s (l++m) = T.walk s l * T.walk s m := (T.parse s).map_mul (FreeGroup.mk l) (FreeGroup.mk m)

theorem walk_inv (s : Bool) (l : T.P.Tape) :
    T.walk s (FreeGroup.invRev l) = (T.walk s l)⁻¹ := (T.parse s).map_inv (FreeGroup.mk l)

theorem walk_route (s : Bool) (x y : T.P.B) :
    T.walk s (T.route s x y) = x⁻¹*y := by
  rw [walk,route,FreeGroup.mk_toWord,T.parse_code]

theorem route_walk (s : Bool) (x : T.P.B) (h : FreeGroup.IsReduced l) :
    T.route s x (x*T.walk s l) = l := by
  rw [route,inv_mul_cancel_left,walk,T.code_parse,FreeGroup.toWord_mk,h.reduce_eq]

theorem route_reduced (s : Bool) (x y : T.P.B) :
    FreeGroup.IsReduced (T.route s x y) := FreeGroup.isReduced_toWord

theorem dist_walk (s : Bool) (x : T.P.B) (h : FreeGroup.IsReduced l) :
    T.dist s x (x*T.walk s l) = l.length := by rw [dist,T.route_walk s x h]

theorem dist_walk_le (s : Bool) (x : T.P.B) (l : T.P.Tape) :
    T.dist s x (x*T.walk s l) ≤ l.length := by
  rw [dist,route,inv_mul_cancel_left,walk,T.code_parse]
  exact FreeGroup.norm_mk_le

@[simp] theorem dist_self (s : Bool) (x : T.P.B) : T.dist s x x = 0 := by
  rw [dist,route,inv_mul_cancel,map_one,FreeGroup.toWord_one];rfl

theorem dist_symm (s : Bool) (x y : T.P.B) : T.dist s x y = T.dist s y x := by
  rw [dist,route,← FreeGroup.invRev_length,← FreeGroup.toWord_inv,← map_inv,
    mul_inv_rev,inv_inv]
  rfl

theorem triangle (s : Bool) (x y z : T.P.B) :
    T.dist s x z ≤ T.dist s x y + T.dist s y z := by
  unfold dist route
  rw [show x⁻¹*z = x⁻¹*y*(y⁻¹*z) by rw [mul_assoc,mul_inv_cancel_left],map_mul]
  exact FreeGroup.norm_mul_le _ _

theorem dist_move (s : Bool) (a x y : T.P.B) :
    T.dist s (a*x) (a*y) = T.dist s x y := by
  unfold dist route
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem dist_zero (h : T.dist s x y = 0) : x = y := by
  have hh : T.route s x y = [] := List.length_eq_zero_iff.mp h
  have he := T.walk_route s x y
  rw [hh,T.walk_nil] at he
  exact inv_mul_eq_one.mp he.symm

theorem choose_route (s : Bool) (x y : T.P.B) :
    ∃ l, y = x*T.walk s l ∧ FreeGroup.IsReduced l :=
  ⟨_,by rw [T.walk_route,mul_inv_cancel_left],T.route_reduced s x y⟩

end Parafree.Coherence.Twin

end

/-!
## Metric intervals and subsegments of a free path
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


theorem left_red (h : FreeGroup.IsReduced (l++m)) : FreeGroup.IsReduced l :=
  h.infix List.infix_append_left
theorem right_red (h : FreeGroup.IsReduced (l++m)) : FreeGroup.IsReduced m :=
  h.infix List.infix_append_right

theorem bet_start (s : Bool) (x y : T.P.B) : T.Bet s x x y := by
  rw [Bet,T.dist_self,zero_add]

theorem bet_end (s : Bool) (x y : T.P.B) : T.Bet s x y y := by
  rw [Bet,T.dist_self,add_zero]

theorem bet_walk (s : Bool) (x : T.P.B) (h : FreeGroup.IsReduced (l++m)) :
    T.Bet s x (x*T.walk s l) (x*T.walk s (l++m)) := by
  rw [Bet,T.dist_walk _ _ h,T.dist_walk _ _ (T.left_red h),
    T.walk_append,← mul_assoc,T.dist_walk _ _ (T.right_red h),List.length_append]

theorem choose_point (h : n ≤ T.dist s x y) : ∃ z, T.Bet s x z y ∧ T.dist s x z = n := by
  obtain ⟨l,rfl,hl⟩ := T.choose_route s x y
  rw [T.dist_walk s x hl] at h
  have he : FreeGroup.IsReduced (l.take n ++ l.drop n) := by rwa [List.take_append_drop]
  refine ⟨x*T.walk s (l.take n),?_,?_⟩
  · have hh := T.bet_walk s x he
    rwa [List.take_append_drop] at hh
  rw [T.dist_walk _ _ (T.left_red he),List.length_take,min_eq_left h]

variable {T}

theorem Bet.add (h : T.Bet s x y z) : T.dist s x z = T.dist s x y + T.dist s y z := h

theorem Bet.sym (h : T.Bet s x y z) : T.Bet s z y x := by
  rw [Bet,T.dist_symm s z x,T.dist_symm s z y,T.dist_symm s y x,h.add,Nat.add_comm]

theorem Bet.move (h : T.Bet s x y z) (b : T.P.B) : T.Bet s (b*x) (b*y) (b*z) := by
  rw [Bet,T.dist_move,T.dist_move,T.dist_move,h.add]

theorem Bet.le (h : T.Bet s x y z) : T.dist s x y ≤ T.dist s x z := by rw [h.add];omega

theorem Bet.split (h : T.Bet s x y z) (e : T.Bet s x p y) :
    T.Bet s x p z ∧ T.Bet s p y z := by
  have h₁ := T.triangle s x p z
  have h₂ := T.triangle s p y z
  have h₃ := h.add
  have h₄ := e.add
  unfold Bet
  omega

theorem Bet.first (h : T.Bet s x y z) (e : T.Bet s x p y) : T.Bet s x p z :=
  (h.split e).1

theorem Bet.last (h : T.Bet s x y z) (e : T.Bet s y p z) : T.Bet s x p z :=
  (h.sym.first e.sym).sym

theorem Bet.inside (h : T.Bet s x y z) (e : T.Bet s x p y) : T.Bet s p y z :=
  (h.split e).2

end Parafree.Coherence.Twin

end

/-!
## Tripod decomposition by maximal cancellation
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


theorem overlap (s : Bool) (x y z : T.P.B) :
    ∃ l c m, T.route s x y = l ++ FreeGroup.invRev c ∧
      T.route s y z = c ++ m ∧ T.route s x z = l ++ m := by
  obtain ⟨l,c,m,h₁,h₂,he⟩ := T.P.maximal_overlap _ _ (T.route_reduced s x y)
    (T.route_reduced s y z)
  refine ⟨l,c,m,h₁,h₂,?_⟩
  have hh : T.walk s (l++m) = x⁻¹*z := by
    have hu : T.walk s (T.route s x y) * T.walk s (T.route s y z) = x⁻¹*z := by
      rw [T.walk_route,T.walk_route,mul_assoc,mul_inv_cancel_left]
    rw [h₁,h₂,T.walk_append,T.walk_append,T.walk_inv,mul_assoc,inv_mul_cancel_left] at hu
    rwa [T.walk_append]
  have hw := T.route_walk s x he
  rwa [hh,mul_inv_cancel_left] at hw

theorem median (s : Bool) (x y z : T.P.B) :
    ∃ p, T.Bet s x p y ∧ T.Bet s y p z ∧ T.Bet s x p z := by
  obtain ⟨l,c,m,h₁,h₂,h₃⟩ := T.overlap s x y z
  have h₄ : x*T.walk s l = y*T.walk s c := by
    have hh := congrArg (fun w => x*T.walk s w * T.walk s c) h₁
    rwa [T.walk_route,mul_inv_cancel_left,T.walk_append,T.walk_inv,← mul_assoc,
        inv_mul_cancel_right,eq_comm] at hh
  refine ⟨x*T.walk s l,?_,?_,?_⟩
  · have hh := T.bet_walk s x (show FreeGroup.IsReduced (l++FreeGroup.invRev c) from
      h₁ ▸ T.route_reduced s x y)
    rwa [← h₁,T.walk_route,mul_inv_cancel_left] at hh
  · have hh := T.bet_walk s y (show FreeGroup.IsReduced (c++m) from h₂ ▸ T.route_reduced s y z)
    rw [h₄]
    rwa [← h₂,T.walk_route,mul_inv_cancel_left] at hh
  have hh := T.bet_walk s x (show FreeGroup.IsReduced (l++m) from h₃ ▸ T.route_reduced s x z)
  rwa [← h₃,T.walk_route,mul_inv_cancel_left] at hh

variable {T}

theorem Bet.concat (h : T.Bet s x y z) :
    T.route s x z = T.route s x y ++ T.route s y z := by
  obtain ⟨l,c,m,h₁,h₂,h₃⟩ := T.overlap s x y z
  have hh := h.add
  unfold dist at hh
  rw [h₁,h₂,h₃,List.length_append,List.length_append,List.length_append,
    FreeGroup.invRev_length] at hh
  rw [h₁,h₂,h₃,List.length_eq_zero_iff.mp (show c.length = 0 by omega)]
  simp

end Parafree.Coherence.Twin

end

/-!
## Linear order on a tree interval and thin triangles
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


theorem bet_prefix (e : T.route s x q = T.route s x p ++ l) :
    T.Bet s x p q := by
  have hh := T.bet_walk s x (show FreeGroup.IsReduced (T.route s x p ++ l)
    from e ▸ T.route_reduced s x q)
  rwa [← e,T.walk_route,T.walk_route,mul_inv_cancel_left,mul_inv_cancel_left] at hh

theorem route_inj (h : T.route s x p = T.route s x q) : p = q := by
  have he := T.walk_route s x p
  rw [h,T.walk_route] at he
  exact mul_left_cancel he.symm

variable {T}

theorem Bet.order (hp : T.Bet s x p y) (hq : T.Bet s x q y) (he : T.dist s x p ≤ T.dist s x q) :
    T.Bet s x p q := by
  have hh := hp.concat.symm.trans hq.concat
  rcases List.append_eq_append_iff.mp hh with ⟨l,e,_⟩|⟨l,e,_⟩
  · exact T.bet_prefix e
  have hf := congrArg List.length e
  rw [List.length_append] at hf
  unfold dist at he
  rw [List.length_eq_zero_iff.mp (show l.length = 0 by omega),List.append_nil] at e
  rw [T.route_inj e]
  exact T.bet_end _ _ _

theorem Bet.unique (hp : T.Bet s x p y) (hq : T.Bet s x q y) (he : T.dist s x p = T.dist s x q) :
    p = q := by
  have hh := (hp.order hq he.le).add
  exact T.dist_zero (s := s) (by omega)

theorem Bet.slim (hp : T.Bet s x p y) (z : T.P.B) : T.Bet s x p z ∨ T.Bet s z p y := by
  obtain ⟨m,hx,hz,hy⟩ := T.median s x z y
  rcases le_total (T.dist s x p) (T.dist s x m) with h|h
  · exact Or.inl (hx.first (hp.order hy h))
  exact Or.inr (hz.last (hp.inside (hy.order hp h)))

theorem Bet.convex (hp : T.Bet s x p y) (hq : T.Bet s x q y) (ha : T.Bet s p a q) :
    T.Bet s x a y := by
  rcases ha.slim x with h|h
  · exact hp.first h.sym
  exact hq.first h

theorem Bet.metric (hp : T.Bet s x p y) (hq : T.Bet s x q y) (he : T.dist s x p ≤ T.dist s x q) :
    T.dist s x q = T.dist s x p + T.dist s p q := (hp.order hq he).add

end Parafree.Coherence.Twin

end

/-!
## Integer parameters on a tree segment
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


def point (s : Bool) (x y : T.P.B) (i : ℕ) :=
  if h : i ≤ T.dist s x y then (T.choose_point h).choose else y

theorem point_spec (h : n ≤ T.dist s x y) :
    T.Bet s x (T.point s x y n) y ∧ T.dist s x (T.point s x y n) = n := by
  rw [point,dif_pos h]
  exact (T.choose_point h).choose_spec

theorem point_bet (s : Bool) (x y : T.P.B) (i : ℕ) : T.Bet s x (T.point s x y i) y := by
  by_cases h : i ≤ T.dist s x y
  · exact (T.point_spec h).1
  rw [point,dif_neg h]
  exact T.bet_end _ _ _

theorem point_dist (h : n ≤ T.dist s x y) : T.dist s x (T.point s x y n) = n :=
  (T.point_spec h).2

@[simp] theorem point_zero (s : Bool) (x y : T.P.B) : T.point s x y 0 = x :=
  (T.dist_zero (T.point_dist (Nat.zero_le _))).symm

@[simp] theorem point_end (s : Bool) (x y : T.P.B) : T.point s x y (T.dist s x y) = y :=
  (T.point_bet _ _ _ _).unique (T.bet_end _ _ _) (T.point_dist le_rfl)

theorem point_order (hk : k ≤ n) (hn : n ≤ T.dist s x y) :
    T.Bet s x (T.point s x y k) (T.point s x y n) :=
  (T.point_bet _ _ _ _).order (T.point_bet _ _ _ _)
    (by rw [T.point_dist (hk.trans hn),T.point_dist hn];exact hk)

theorem point_gap (hk : k ≤ n) (hn : n ≤ T.dist s x y) :
    n = k + T.dist s (T.point s x y k) (T.point s x y n) := by
  have he := (T.point_order hk hn).add
  rwa [T.point_dist hn,T.point_dist (hk.trans hn)] at he

theorem point_chain (hk : k ≤ n) (hn : n ≤ r) (hr : r ≤ T.dist s x y) :
    T.Bet s (T.point s x y k) (T.point s x y n) (T.point s x y r) :=
  (T.point_order hn hr).inside (T.point_order hk (hn.trans hr))

theorem point_walk (h : n ≤ T.dist s x y) :
    T.point s x y n = x*T.walk s ((T.route s x y).take n) := by
  obtain ⟨l,rfl,hl⟩ := T.choose_route s x y
  have hh : FreeGroup.IsReduced (l.take n ++ l.drop n) := by rwa [List.take_append_drop]
  have hb := T.bet_walk s x hh
  rw [List.take_append_drop] at hb
  rw [T.route_walk _ _ hl]
  apply (T.point_spec h).1.unique hb
  rw [T.point_dist h,T.dist_walk _ _ (T.left_red hh),List.length_take]
  rw [T.dist_walk _ _ hl] at h
  exact (min_eq_left h).symm

end Parafree.Coherence.Twin

end

/-!
## Finite balls in both tree metrics
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


def ball (s : Bool) (x : T.P.B) (n : ℕ) : Set T.P.B := {y | T.dist s x y ≤ n}

theorem letter_of_one (h : T.dist s x y = 1) : ∃ c : T.P.Ltr, x*T.walk s [c] = y := by
  obtain ⟨l,rfl,hg⟩ := T.choose_route s x y
  rw [T.dist_walk _ _ hg] at h
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp h
  exact ⟨i,rfl⟩

theorem finite_ball (s : Bool) (x : T.P.B) (n : ℕ) : (T.ball s x n).Finite := by
  induction n generalizing x with
  | zero =>
    apply (Set.finite_singleton x).subset
    exact fun _ h => (T.dist_zero (Nat.eq_zero_of_le_zero h)).symm
  | succ n ih =>
    apply ((Set.finite_iUnion (fun c : T.P.Ltr => ih (x*T.walk s [c]))).insert x).subset
    intro y hy
    change T.dist s x y ≤ n+1 at hy
    by_cases hn : T.dist s x y = 0
    · exact Or.inl (T.dist_zero hn).symm
    obtain ⟨z,hz,hk⟩ := T.choose_point (show 1 ≤ T.dist s x y by omega)
    obtain ⟨i,rfl⟩ := T.letter_of_one hk
    refine Or.inr (Set.mem_iUnion.mpr ⟨i,?_⟩)
    change T.dist s (x*T.walk s [i]) y ≤ n
    have := hz.add
    omega

theorem walk_letter (s : Bool) (i : T.P.X) : T.walk s [(i,true)] = T.basis s i :=
  T.parse_of _ _

theorem walk_back (s : Bool) (i : T.P.X) : T.walk s [(i,false)] = (T.basis s i)⁻¹ := by
  change T.walk s (FreeGroup.invRev [(i,true)]) = _
  rw [T.walk_inv,T.walk_letter]

theorem basis_dist (s : Bool) (x : T.P.B) (i : T.P.X) :
    T.dist s x (x*T.basis s i) = 1 := by
  rw [dist,route,inv_mul_cancel_left,T.code_basis,FreeGroup.toWord_of];rfl

theorem adj_iff (h : T.dist s x y = 1) :
    (∃ i, y = x*T.basis s i) ∨ ∃ i, x = y*T.basis s i := by
  obtain ⟨⟨i,u⟩,rfl⟩ := T.letter_of_one h
  cases u
  · exact Or.inr ⟨i,by rw [T.walk_back,inv_mul_cancel_right]⟩
  exact Or.inl ⟨i,by rw [T.walk_letter]⟩

theorem ball_delta (s : Bool) (x y : T.P.B) (n : ℕ) :
    x⁻¹*y ∈ T.ball s 1 n ↔ T.dist s x y ≤ n := by
  change T.dist s 1 (x⁻¹*y) ≤ _ ↔ _
  rw [← T.dist_move s x,mul_one,mul_inv_cancel_left]

end Parafree.Coherence.Twin

end

/-!
## A uniform comparison constant for the two tree metrics
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


structure Scale (k : ℕ) : Prop where
  pos : 1 ≤ k
  bound : ∀ s t (c : T.P.Ltr), T.dist s 1 (T.walk t [c]) ≤ k

theorem scale : ∃ k, T.Scale k := by
  obtain ⟨k,hk⟩ := Special.Graph.uniform
    (fun p : Bool × Bool × T.P.Ltr => T.dist p.1 1 (T.walk p.2.1 [p.2.2]))
  exact ⟨k+1,by omega,fun s t c => (hk (s,t,c)).trans (Nat.le_succ _)⟩

variable {T}

theorem Scale.letter (h : T.Scale k) (s t : Bool) (x : T.P.B) (c : T.P.Ltr) :
    T.dist s x (x*T.walk t [c]) ≤ k := by
  have hh := (T.dist_move s x 1 (T.walk t [c])).le.trans (h.bound s t c)
  rwa [mul_one] at hh

theorem Scale.walk (h : T.Scale k) (s t : Bool) (x : T.P.B) (l : T.P.Tape) :
    T.dist s x (x*T.walk t l) ≤ l.length*k := by
  induction l generalizing x with
  | nil => simp [T.walk_nil]
  | cons c l ih =>
    rw [show c::l = [c] ++ l from rfl,T.walk_append,← mul_assoc,List.length_append,
      Nat.add_mul]
    exact (T.triangle s _ (x*T.walk t [c]) _).trans (Nat.add_le_add (by simpa using h.letter s t x c) (ih _))

theorem Scale.change (h : T.Scale k) (s t : Bool) (x y : T.P.B) :
    T.dist s x y ≤ T.dist t x y * k := by
  have hh := h.walk s t x (T.route t x y)
  rw [T.walk_route,mul_inv_cancel_left] at hh
  exact hh

theorem Scale.edge (h : T.Scale k) (s : Bool) (he : T.dist t x y = 1) :
    T.dist s x y ≤ k := by simpa only [he,one_mul] using h.change s t x y

theorem Scale.ball (h : T.Scale k) (s : Bool) (he : T.dist t x y ≤ n) :
    T.dist s x y ≤ n*k := (h.change s t x y).trans (Nat.mul_le_mul_right k he)

theorem Scale.bound_set (h : T.Scale k) (D : Set T.P.B) (hd : D.Finite) :
    ∃ n, ∀ s, ∀ a ∈ D, T.dist s 1 a ≤ n := by
  let _ := hd.to_subtype
  obtain ⟨n,hn⟩ := Special.Graph.uniform (fun a : D => T.dist false 1 a.val)
  exact ⟨n*k, fun s a ha => h.ball s (hn ⟨a,ha⟩)⟩

end Parafree.Coherence.Twin

end
