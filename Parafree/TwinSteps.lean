module

public import Parafree.TwinPair
public import Parafree.TwinCriterion
import Lean.Elab.Tactic.Omega

/-!
# A free extension with prescribed finite states
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


variable {h n r : ℕ} {u v w : T.P.B} {j : T.P.X}

def paint (s : Bool) (f : F.Q → T.P.X → P.graph.Cox) :
    P.graph.Travel T.P.B F.Q :=
  Graph.Travel.byWreath (T.lift s fun i =>
    wrap (T.base F (T.basis s i)) (fun x => f x i))

theorem paint_state (s : Bool) (f : F.Q → T.P.X → P.graph.Cox) :
    (P.paint s f).state = T.base F := by
  apply T.lift_ext s
  intro i
  change (T.lift s (fun j => wrap (T.base F (T.basis s j)) (fun x => f x j))
    (T.basis s i)).right = _
  rw [T.lift_basis,wrap_right]

theorem paint_basis (s : Bool) (f : F.Q → T.P.X → P.graph.Cox) (x : F.Q) (i : T.P.X) :
    (P.paint s f).run x (T.basis s i) = f x i := by
  change (T.lift s (fun j => wrap (T.base F (T.basis s j)) (fun x => f x j))
    (T.basis s i)).left x⁻¹ = _
  rw [T.lift_basis,wrap_run]

def tone (s : Bool) := P.paint s fun x i => P.graph.gen (T.ink F x s i)

def dash (x : F.Q) (s : Bool) (a b : T.P.B) : P.graph.Cox :=
  ((P.tone s).run x a)⁻¹ * (P.tone s).run x b

theorem dash_step (x : F.Q) (s : Bool) (a : T.P.B) (i : T.P.X) :
    P.dash x s a (a*T.basis s i) = P.graph.gen (T.ink F (x*T.base F a) s i) := by
  rw [dash,Travel.mul,inv_mul_cancel_left,tone,P.paint_state,P.paint_basis]

@[simp] theorem dash_refl (x : F.Q) (s : Bool) (a : T.P.B) : P.dash x s a a = 1 :=
  inv_mul_cancel _

theorem dash_sym (x : F.Q) (s : Bool) (a b : T.P.B) :
    P.dash x s b a = (P.dash x s a b)⁻¹ := by rw [dash,dash,mul_inv_rev,inv_inv]

theorem dash_mul (x : F.Q) (s : Bool) (a b c : T.P.B) :
    P.dash x s a b * P.dash x s b c = P.dash x s a c := by
  unfold dash
  rw [mul_assoc,mul_inv_cancel_left]

end Parafree.Coherence.Twin.Stencil

end

/-!
## The combined horizontal map
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


variable {h n r : ℕ} {u v w : T.P.B} {j : T.P.X}

def thread : P.graph.Travel T.P.B F.Q :=
  P.paint false fun x i => (P.tone false).run x (T.basis false i) *
    (P.tone true).run x (T.basis false i)

def seg (x : F.Q) (a b : T.P.B) : P.graph.Cox :=
  (P.thread.run x a)⁻¹ * P.thread.run x b

theorem thread_mul (x : F.Q) (a b : T.P.B) :
    P.thread.run x (a*b) = P.thread.run x a *
      P.thread.run (x*T.base F a) b := by
  rw [P.thread.mul,show P.thread.state = T.base F from P.paint_state _ _]

theorem seg_base (x : F.Q) (a b : T.P.B) :
    P.seg x a (a*b) = P.thread.run (x*T.base F a) b := by
  rw [seg,P.thread_mul,inv_mul_cancel_left]

theorem dash_base (x : F.Q) (s : Bool) (a b : T.P.B) :
    P.dash x s a (a*b) = (P.tone s).run (x*T.base F a) b := by
  rw [dash,Travel.mul,inv_mul_cancel_left,show (P.tone s).state = T.base F from P.paint_state _ _]

theorem seg_start (x : F.Q) (a : T.P.B) (i : T.P.X) :
    P.seg x a (a*T.basis false i) =
      P.dash x false a (a*T.basis false i) * P.dash x true a (a*T.basis false i) := by
  rw [P.seg_base,P.dash_base,P.dash_base,thread,P.paint_basis]

@[simp] theorem seg_refl (x : F.Q) (a : T.P.B) : P.seg x a a = 1 := inv_mul_cancel _

theorem seg_sym (x : F.Q) (a b : T.P.B) :
    P.seg x b a = (P.seg x a b)⁻¹ := by rw [seg,seg,mul_inv_rev,inv_inv]

theorem seg_mul (x : F.Q) (a b c : T.P.B) :
    P.seg x a b * P.seg x b c = P.seg x a c := by
  unfold seg
  rw [mul_assoc,mul_inv_cancel_left]

@[simp] theorem seg_one (x : F.Q) (a : T.P.B) : P.seg x 1 a = P.thread.run x a := by
  rw [seg,Travel.one,inv_one,one_mul]

end Parafree.Coherence.Twin.Stencil

end

/-!
## Induction and order on tree paths
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {s t : Bool} {x y z p q a b c d : T.P.B} {l m : T.P.Tape} {i j : T.P.X}
    {k n r : ℕ}


theorem along (s : Bool) (R : T.P.B → T.P.B → Prop)
    (hrefl : ∀ a, R a a) (hsym : ∀ a b, R a b → R b a)
    (htr : ∀ a b c, R a b → R b c → R a c)
    (h : ∀ a i, T.Via s x y a i → R a (a*T.basis s i)) : R x y := by
  induction e : T.dist s x y using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases hn : n = 0
    · rw [T.dist_zero (e.trans hn)]
      exact hrefl _
    obtain ⟨p,hp,hd⟩ := T.choose_point (show 1 ≤ T.dist s x y by omega)
    have hh := hp.add
    apply htr x p y
    · rcases T.adj_iff hd with ⟨i,hi⟩|⟨i,hi⟩
      · rw [hi]
        exact h x i ⟨T.bet_start _ _ _,hi ▸ hp⟩
      rw [hi]
      exact hsym _ _ (h p i ⟨hp,hi ▸ T.bet_start s x y⟩)
    apply ih (T.dist s p y) (by omega) _ rfl
    intro a i ha
    exact h a i ⟨hp.last ha.1,hp.last ha.2⟩

variable {T}

theorem Via.oriented (h : T.Via s x y a i) :
    (T.Bet s x a (a*T.basis s i) ∧ T.Bet s a (a*T.basis s i) y) ∨
    (T.Bet s y a (a*T.basis s i) ∧ T.Bet s a (a*T.basis s i) x) := by
  rcases le_total (T.dist s x a) (T.dist s x (a*T.basis s i)) with he|he
  · have hh := h.1.order h.2 he
    exact Or.inl ⟨hh,h.2.inside hh⟩
  have hh := h.2.order h.1 he
  exact Or.inr ⟨(h.1.inside hh).sym,hh.sym⟩

theorem no_first (h : T.Bet s x a (a*T.basis s i)) : ¬T.Via s x a a i := by
  intro e
  have h₁ := h.add
  have h₂ := e.2.add
  have := T.basis_dist s a i
  omega

theorem no_last (h : T.Bet s a (a*T.basis s i) y) :
    ¬T.Via s (a*T.basis s i) y a i := by
  intro e
  have h₁ := h.add
  have h₂ := e.1.add
  have := T.basis_dist s a i
  omega

end Parafree.Coherence.Twin

end

/-!
## Control of the letters in each of the two projections
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


variable {h n r : ℕ} {u v w : T.P.B} {j : T.P.X}

theorem dash_par {U : Set (T.Ink F)}
    (he : ∀ c i, T.Via s a b c i → T.ink F (x*T.base F c) s i ∈ U) :
    P.dash x s a b ∈ P.graph.par U := by
  refine T.along s (fun a b => P.dash x s a b ∈ P.graph.par U) ?_ ?_ ?_ ?_
  · intro a
    rw [P.dash_refl]
    exact Subgroup.one_mem _
  · intro a b h
    rw [P.dash_sym]
    exact Subgroup.inv_mem _ h
  · intro a b c hab hbc
    rw [← P.dash_mul x s a b c]
    exact Subgroup.mul_mem _ hab hbc
  · intro a i ha
    rw [P.dash_step]
    exact P.graph.generator (he _ _ ha)

def traceSet (T : Twin G) (F : Stage G) (x : F.Q) (s : Bool) (a b : T.P.B) : Set (T.Ink F) :=
  {l | ∃ c i, T.Via s a b c i ∧ l = T.ink F (x*T.base F c) s i}

theorem dash_in (x : F.Q) (s : Bool) (a b : T.P.B) :
    P.dash x s a b ∈ P.graph.par (traceSet T F x s a b) :=
  P.dash_par (fun c i h => ⟨c,i,h,rfl⟩)

theorem dash_comm {U V : Set (T.Ink F)} {d e : P.graph.Cox}
    (hd : d ∈ P.graph.par U) (he : e ∈ P.graph.par V)
    (h : ∀ l ∈ U, ∀ m ∈ V, P.graph.adj l m) :
    d * e = e * d := by
  apply P.graph.par_induction (P := fun a => a * e = e * a) hd
  · rw [mul_one,one_mul]
  intro y hy i hi
  have hh := P.graph.star_comm i (P.graph.par_mono (D := V)
    (fun _ hm => Or.inr (h i hi _ hm)) he)
  rw [mul_assoc,hh,← mul_assoc,hy,mul_assoc]

end Parafree.Coherence.Twin.Stencil

end

/-!
## How large the finite displacement set needs to be
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


variable {h n r : ℕ} {u v w : T.P.B} {j : T.P.X}

def margin (h : ℕ) := h*h*h

structure Fits (h : ℕ) : Prop where
  scale : T.Scale h
  large : T.ball false 1 (margin h + margin h) ⊆ P.D

variable {P}

theorem Fits.close (hc : P.Fits h) (he : T.dist false a b ≤ h)
    (hu : T.Bet s a c b) : T.dist false a c ≤ margin h :=
  hc.scale.ball false (hu.le.trans (hc.scale.ball s he))

theorem Fits.offset (hc : P.Fits h) (ha : T.dist false u a ≤ margin h)
    (hb : T.dist false u b ≤ margin h) : a⁻¹*b ∈ P.D := by
  apply hc.large
  rw [T.ball_delta]
  rw [T.dist_symm false u a] at ha
  exact (T.triangle false a u b).trans (Nat.add_le_add ha hb)

theorem Fits.zone (hc : P.Fits h) (x : F.Q) (s : Bool)
    (ha : T.dist false u a ≤ margin h) (hb : T.dist false u b ≤ margin h) :
    T.zone F P.D s (x*T.base F a) (x*T.base F b) := by
  have he := T.zone_base (hc.offset ha hb) s (x*T.base F a)
  rwa [map_mul,map_inv,mul_assoc,mul_inv_cancel_left] at he

theorem Fits.fog (hc : P.Fits h) (x : F.Q) (s : Bool)
    (he : T.dist false a b ≤ h) :
    P.dash x (!s) a b ∈ P.graph.par (P.cloud (x*T.base F a) s) := by
  apply P.dash_par
  intro c i hu
  exact ⟨_,hc.zone x s (u := a) (by simp) (hc.close he hu.1),i,rfl⟩

theorem Fits.basis (hc : P.Fits h) (a : T.P.B) (s : Bool) (i : T.P.X) :
    T.dist false a (a*T.basis s i) ≤ h := hc.scale.edge _ (T.basis_dist s a i)

end Parafree.Coherence.Twin.Stencil

end

/-!
## Commuting the two projections over short paths
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


variable {h n r : ℕ} {u v w : T.P.B} {j : T.P.X}

variable {P}

theorem Fits.parallel (hc : P.Fits h) (x : F.Q) (hs : s ≠ t)
    (he : T.dist false a b ≤ h) :
    P.dash x s a b * P.dash x t a b = P.dash x t a b * P.dash x s a b := by
  apply P.dash_comm (P.dash_in x s a b) (P.dash_in x t a b)
  rintro _ ⟨p,i,hp,rfl⟩ _ ⟨q,j,hq,rfl⟩
  exact P.zone_adj (hc.zone x s (hc.close he hp.1) (hc.close he hq.1)) hs _ _

theorem Fits.corner (hc : P.Fits h) (x : F.Q) (hs : s ≠ t)
    (he : T.dist false a b ≤ h) (hf : T.dist false b c ≤ h) :
    P.dash x s a b * P.dash x t b c = P.dash x t b c * P.dash x s a b := by
  apply P.dash_comm (P.dash_in x s a b) (P.dash_in x t b c)
  rintro _ ⟨p,i,hp,rfl⟩ _ ⟨q,j,hq,rfl⟩
  rw [T.dist_symm] at he
  exact P.zone_adj (hc.zone x s (hc.close he hp.1.sym) (hc.close hf hq.1)) hs _ _

theorem Fits.letter (hc : P.Fits h) (x : F.Q)
    (he : T.dist false a b = 1) :
    P.seg x a b = P.dash x false a b * P.dash x true a b := by
  have hh : T.dist false a b ≤ h := he.le.trans hc.scale.pos
  rcases T.adj_iff he with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact P.seg_start x a i
  rw [hc.parallel x Bool.false_ne_true hh,P.seg_sym x b (b*T.basis false i),P.seg_start,
    mul_inv_rev,← P.dash_sym,← P.dash_sym]

end Parafree.Coherence.Twin.Stencil

end

/-!
## Factorisation for every step in either tree
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


variable {h n r : ℕ} {u v w : T.P.B} {j : T.P.X}

variable {P}

theorem Fits.product (hc : P.Fits h) (x : F.Q)
    (he : T.dist false a b ≤ h) :
    P.seg x a b = P.dash x false a b * P.dash x true a b := by
  induction e : T.dist false a b using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases hn : n = 0
    · rw [T.dist_zero (e.trans hn)]
      simp
    obtain ⟨c,hc',hd⟩ := T.choose_point (show 1 ≤ T.dist false a b by omega)
    have hh := hc'.add
    have h₁ : T.dist false a c ≤ h := hd.le.trans hc.scale.pos
    have h₂ : T.dist false c b ≤ h := by omega
    rw [← P.seg_mul x a c b,hc.letter x hd,ih (T.dist false c b) (by omega) h₂ rfl]
    rw [mul_assoc,← mul_assoc (P.dash x true a c),
      hc.corner x (show true ≠ false by decide) h₁ h₂,mul_assoc (P.dash x false c b),
      P.dash_mul,← mul_assoc,P.dash_mul]

theorem Fits.forward (hc : P.Fits h) (x : F.Q) (s : Bool)
    (a : T.P.B) (i : T.P.X) :
    P.seg x a (a*T.basis s i) = P.dash x (!s) a (a*T.basis s i) *
      P.graph.gen (T.ink F (x*T.base F a) s i) := by
  rw [hc.product x (hc.basis a s i)]
  cases s
  · rw [hc.parallel x Bool.false_ne_true (hc.basis a false i),P.dash_step]
    rfl
  rw [P.dash_step x true]
  rfl

theorem Fits.attach (hc : P.Fits h) (x : F.Q) (s : Bool) (i : T.I) :
    ∃ d ∈ P.graph.par (P.cloud x s), P.thread.run x (T.j s (IsFreeGroup.of i)) =
      d * P.graph.gen (T.ink F x s (.inl i)) := by
  have he := hc.forward x s 1 (.inl i)
  have hh := hc.fog x s (hc.basis 1 s (.inl i))
  rw [one_mul,P.seg_one,T.basis_inl,map_one,mul_one] at he
  rw [one_mul,map_one,mul_one,T.basis_inl] at hh
  exact ⟨_,hh,he⟩

end Parafree.Coherence.Twin.Stencil

end

/-!
## Horizontal paths have only the labels of their own layer
-/

noncomputable section

namespace Parafree.Coherence.Twin.Stencil

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] {T : Twin G} {F K : Stage G}
    (P : T.Stencil K F) {s t : Bool} {a b c d g : T.P.B} {u₁ u₂ : T.P.A}
    {x y z p q : F.Q} {i k : T.P.X} {l m : T.Ink F}


variable {h n r : ℕ} {u v w : T.P.B} {j : T.P.X}

variable {P}

theorem Fits.seg_par (hc : P.Fits h) (s : Bool) {U : Set (T.Ink F)}
    (he : ∀ c i, T.Via s a b c i → T.ink F (x*T.base F c) s i ∈ U)
    (hu : ∀ c, P.cloud (x*T.base F c) s ⊆ U) :
    P.seg x a b ∈ P.graph.par U := by
  refine T.along s (fun a b => P.seg x a b ∈ P.graph.par U) ?_ ?_ ?_ ?_
  · intro a
    rw [P.seg_refl]
    exact Subgroup.one_mem _
  · intro a b h
    rw [P.seg_sym]
    exact Subgroup.inv_mem _ h
  · intro a b c hab hbc
    rw [← P.seg_mul x a b c]
    exact Subgroup.mul_mem _ hab hbc
  intro c i ha
  rw [hc.forward x s]
  exact Subgroup.mul_mem _ (P.graph.par_mono (hu c) (hc.fog x s (hc.basis c s i)))
    (P.graph.generator (he _ _ ha))

theorem Fits.seg_floor (hc : P.Fits h) (x : F.Q) (a b : T.P.B) :
    P.seg x a b ∈ P.graph.par (floor T F x) := by
  refine hc.seg_par false (fun c i _ => mem_floor c x false i) ?_
  intro c
  rw [floor_eq (show T.same F x (x*T.base F c) from ⟨_,rfl⟩)]
  exact P.cloud_sub _ _

theorem Fits.inside (hc : P.Fits h) (x : F.Q) (b : T.P.B) :
    P.thread.run x b ∈ P.graph.par (floor T F x) := by
  rw [← P.seg_one]
  exact hc.seg_floor _ _ _

theorem cloud_avoids (P : T.Stencil K F) (x : F.Q) (s : Bool) (a c : T.P.B) (i : T.P.X) :
    T.ink F (x*T.base F a) s i ∉ P.cloud (x*T.base F c) s := by
  rintro ⟨y,h,j,he⟩
  have hh : T.same F (x*T.base F a) y :=
    (show T.same F x (x*T.base F a) from ⟨a,rfl⟩).sym.trans
      ((show T.same F x (x*T.base F c) from ⟨c,rfl⟩).trans h.same)
  have he' := (P.clear.ink hh he).2.1
  cases s <;> contradiction

end Parafree.Coherence.Twin.Stencil

end
