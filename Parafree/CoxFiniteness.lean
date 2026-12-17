module

public import Parafree.CoxOrder
import Lean.Elab.Tactic.Omega

/-!
# Nearest points to convex sets and their separating walls
-/

@[expose] public section

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

structure Gate (A : Set R.Cox) (x p : R.Cox) : Prop where
  mem : p ∈ A
  bet : ∀ y ∈ A, R.Bet x p y

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

variable {A B : Set R.Cox} {r : R.Cox} {n j : ℕ}

theorem Solid.gate (ha : R.Solid A) (hn : A.Nonempty) (x : R.Cox) :
    ∃ p, R.Gate A x p := by
  obtain ⟨z,hz⟩ := hn
  have he : ∃ n, ∃ p ∈ A, R.gap p x = n := ⟨_,z,hz,rfl⟩
  obtain ⟨p,hp,hd⟩ := Nat.find_spec he
  refine ⟨p,hp,?_⟩
  intro y hy
  rw [bet_disjoint,Set.disjoint_left]
  intro h hx hy'
  obtain ⟨i,h₁,h₂⟩ := common_step hx hy'
  have hl := ha hp hy (step_bet h₂)
  have hm := Nat.find_min' he ⟨_,hl,rfl⟩
  have hd' := step_down h₁
  omega

theorem Gate.unique (h : R.Gate A x p) (k : R.Gate A x q) : p = q :=
  (h.bet _ k.mem).antisymm (k.bet _ h.mem)

theorem Gate.same (h : R.Gate A x p) (hy : y ∈ A) (hh : k ∈ R.cuts p y) :
    R.side x k = R.side p k :=
  (R.not_cuts x p k).mp (fun he => Set.disjoint_left.mp (h.bet _ hy).disjoint he hh)

theorem Gate.preserve (h : R.Gate A x p) (hy : y ∈ A) (hz : z ∈ A) (hh : k ∈ R.cuts y z) :
    R.side x k = R.side p k := by
  rcases R.cuts_triangle y p z hh with ha|hb
  · rw [R.cuts_symm] at ha
    exact h.same hy ha
  exact h.same hz hb

theorem Gate.contract (hx : R.Gate A x p) (hy : R.Gate A y q) :
    R.cuts p q ⊆ R.cuts x y := by
  intro k hk he
  exact hk ((hx.same hy.mem hk).symm.trans (he.trans (hy.preserve hx.mem hy.mem hk)))

theorem Gate.lip (hx : R.Gate A x p) (hy : R.Gate A y q) :
    R.gap p q ≤ R.gap x y := Set.ncard_le_ncard (hx.contract hy) (cuts_finite _ _)

theorem Gate.interval (hx : R.Gate A x p) (hy : R.Gate A y q)
    (hz : z ∈ A) (hb : R.Bet x z y) : R.Bet p z q := by
  intro k he
  by_contra hn
  have hh : k ∈ R.cuts p z := hn
  have h₁ := hx.preserve hx.mem hz hh
  have h₂ := hy.preserve hx.mem hz hh
  exact hn (h₁.symm.trans (hb k (h₁.trans (he.trans h₂.symm))))

theorem Gate.bound (hx : R.Gate A x p) (hy : y ∈ A) : R.gap x p ≤ R.gap x y :=
  (hx.bet y hy).add ▸ Nat.le_add_right _ _

theorem Gate.of_mem (hx : x ∈ A) : R.Gate A x x := ⟨hx,fun y _ => bet_start x y⟩

end Parafree.Special.Graph

end

/-!
## Medians and perturbations of interval endpoints
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

def Near (A : Set R.Cox) (n : ℕ) (x : R.Cox) : Prop :=
  ∃ a ∈ A, R.gap x a ≤ n

def QC (A : Set R.Cox) (n : ℕ) : Prop :=
  ∀ ⦃x y z⦄, x ∈ A → z ∈ A → R.Bet x y z → R.Near A n y

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

variable {A B : Set R.Cox} {r : R.Cox} {n j : ℕ}

theorem median (x y z : R.Cox) :
    ∃ p, R.Bet x p y ∧ R.Bet y p z ∧ R.Bet z p x := by
  obtain ⟨p,hp⟩ := (solid_interval x y).gate ⟨x,bet_start _ _⟩ z
  exact ⟨p,hp.mem,(hp.bet y (bet_end _ _)).sym,hp.bet x (bet_start _ _)⟩

theorem perturb (h : R.Bet x y z) (p q : R.Cox) :
    ∃ w, R.Bet p w q ∧ R.gap y w ≤ R.gap x p + R.gap z q := by
  obtain ⟨w,hw,h₁,h₂⟩ := median p q y
  refine ⟨w,hw,?_⟩
  have hh : R.cuts y w ⊆ R.cuts x p ∪ R.cuts z q := by
    intro k hk
    by_contra hn
    have e₁ : R.side x k = R.side p k :=
      (R.not_cuts _ _ _).mp (fun h => hn (Or.inl h))
    have e₂ : R.side z k = R.side q k :=
      (R.not_cuts _ _ _).mp (fun h => hn (Or.inr h))
    have ha : R.side y k ≠ R.side x k := fun he => h₂.left hk (he.trans e₁)
    have hb : R.side y k ≠ R.side z k := fun he => h₁.sym.left hk (he.trans e₂)
    exact ha (h k (bit (Ne.symm ha) (Ne.symm hb))).symm
  exact (Set.ncard_le_ncard hh ((cuts_finite _ _).union (cuts_finite _ _))).trans
    (Set.ncard_union_le _ _)

theorem Near.mono (h : R.Near A n x) (hj : n ≤ j) : R.Near A j x := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨p,hp,h.trans hj⟩

theorem Near.self (h : x ∈ A) : R.Near A 0 x := ⟨x,h,(R.gap_self x).le⟩

theorem Near.dist (h : R.Near A n x) (he : R.gap y x ≤ j) : R.Near A (j+n) y := by
  obtain ⟨p,hp,hh⟩ := h
  exact ⟨p,hp,(R.gap_triangle y x p).trans (Nat.add_le_add he hh)⟩

theorem Near.move (h : R.Near A n x) (t : R.Cox) (he : ∀ a ∈ A, t*a ∈ B) :
    R.Near B n (t*x) := by
  obtain ⟨p,hp,hh⟩ := h
  exact ⟨t*p,he p hp,by rw [gap_left]; exact hh⟩

theorem QC.between {i : ℕ} (h : R.QC A i) (hx : R.Near A n x) (hz : R.Near A j z)
    (hy : R.Bet x y z) : R.Near A (n+j+i) y := by
  obtain ⟨p,hp,h₁⟩ := hx
  obtain ⟨q,hq,h₂⟩ := hz
  obtain ⟨w,hw,hh⟩ := perturb hy p q
  exact (h hp hq hw).dist (hh.trans (Nat.add_le_add h₁ h₂))

theorem QC.transfer {i : ℕ} (h : R.QC A i)
    (ha : ∀ a ∈ A, R.Near B n a) (hb : ∀ b ∈ B, R.Near A j b) :
    R.QC B (j+j+i+n) := by
  intro x y z hx hz he
  obtain ⟨w,hw,hh⟩ := h.between (hb _ hx) (hb _ hz) he
  exact (ha _ hw).dist hh

end Parafree.Special.Graph

end

/-!
## The convex hull of a quasiconvex subset is uniformly close
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

variable {A B : Set R.Cox} {r : R.Cox} {n j : ℕ}

theorem label_cover (ha : x ∈ A) (hz : z ∈ R.hull A) (a : S) :
    ∃ y ∈ A, ∀ h ∈ R.cuts x z, h.lab = a → h ∈ R.cuts x y := by
  suffices ∀ U : Set R.Wall, U.Finite → U ⊆ R.cuts x z →
      ∃ y ∈ A, ∀ h ∈ U, h.lab = a → h ∈ R.cuts x y from
    this _ (cuts_finite x z) Set.Subset.rfl
  intro U hf hu
  induction U, hf using Set.Finite.induction_on with
  | empty => exact ⟨x,ha,fun _ h => h.elim⟩
  | @insert h s _ _ ih =>
    have hh : h ∈ R.cuts x z := hu (Or.inl rfl)
    have hs : s ⊆ R.cuts x z := fun _ h => hu (Or.inr h)
    obtain ⟨y,hy,hw⟩ := ih hs
    by_cases he : h.lab = a ∧ h ∉ R.cuts x y
    · obtain ⟨p,hp,hk⟩ := hull_detect hz hh
      refine ⟨p,hp,?_⟩
      rintro k (rfl|hm) hl
      · exact hk
      by_contra hn
      have hy' := hw k hm hl
      have hx := hs hm
      have h₁ : k ∈ R.cuts p z := fun e => hx (((R.not_cuts _ _ _).mp hn).trans e)
      have h₂ : R.side p h = R.side z h := bit (Ne.symm hk) (Ne.symm hh)
      have hc := crossing hy' h₁ ((R.not_cuts _ _ _).mp he.2) h₂ hk
      rw [hl,he.1] at hc
      exact R.loopless a hc
    refine ⟨y,hy,?_⟩
    rintro k (rfl|hm) hl
    · exact of_not_not fun hn => he ⟨hl,hn⟩
    exact hw k hm hl

theorem QC.approx (hc : R.QC A n) (ha : x ∈ A) (hz : z ∈ R.hull A) (hf : D.Finite) :
    ∃ p, R.Bet x p z ∧ R.Near A (D.ncard * n) p ∧
      ∀ h ∈ R.cuts x z, h.lab ∈ D → h ∈ R.cuts x p := by
  induction D, hf using Set.Finite.induction_on with
  | empty =>
    refine ⟨x,bet_start _ _,?_,fun _ _ h => h.elim⟩
    simpa using Near.self ha
  | @insert i d hi hd ih =>
    obtain ⟨p,hp,hb,hw⟩ := ih
    obtain ⟨y,hy,he⟩ := label_cover ha hz i
    obtain ⟨q,h₁,h₂,h₃⟩ := median p y z
    refine ⟨q,hp.right_trans h₃.sym,?_,?_⟩
    · rw [Set.ncard_insert_of_notMem hi hd,Nat.succ_mul]
      exact hc.between hb (Near.self hy) h₁
    intro k hk hk'
    rcases hk' with hk'|hk'
    · have hq : R.side y k = R.side z k := bit (Ne.symm (he k hk hk')) (Ne.symm hk)
      exact fun e => hk (e.trans (h₂.sym k hq.symm).symm)
    have hq : R.side z k = R.side p k := bit (Ne.symm hk) (Ne.symm (hw k hk hk'))
    exact fun e => hk (e.trans (h₃ k hq).symm)

theorem QC.hull_near [Finite S] (hc : R.QC A n) (ha : A.Nonempty)
    (hz : z ∈ R.hull A) : R.Near A (Nat.card S * n) z := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨p,hp,hh,he⟩ := hc.approx hx hz (Set.finite_univ (α := S))
  have hk : R.Bet x z p := bet_left_iff.mpr (fun k hk => he k hk (Set.mem_univ _))
  rw [← hp.antisymm hk]
  rwa [Set.ncard_univ] at hh

end Parafree.Special.Graph

end

/-!
## Finiteness of balls and uniform neighbourhoods
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

def ball (x : R.Cox) (n : ℕ) : Set R.Cox := {y | R.gap x y ≤ n}

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

variable {A B : Set R.Cox} {r : R.Cox} {n j : ℕ}

theorem mem_ball : y ∈ R.ball x n ↔ R.gap x y ≤ n := Iff.rfl

theorem finite_ball [Finite S] (x : R.Cox) (n : ℕ) : (R.ball x n).Finite := by
  induction n generalizing x with
  | zero =>
    apply (Set.finite_singleton x).subset
    intro y h
    exact (gap_zero (Nat.eq_zero_of_le_zero (mem_ball.mp h))).symm
  | succ n ih =>
    apply ((Set.finite_iUnion (fun i : S => ih (x*R.gen i))).insert x).subset
    intro y h
    by_cases he : y = x
    · exact Or.inl he
    have hh : ∃ k, k ∈ R.cuts x y := by
      by_contra hn
      exact he (cuts_ext (fun w => of_not_not fun h => hn ⟨w,h⟩)).symm
    obtain ⟨k,hk⟩ := hh
    obtain ⟨i,hi,_⟩ := common_step hk hk
    refine Or.inr (Set.mem_iUnion.mpr ⟨i,mem_ball.mpr ?_⟩)
    have ht := step_down hi
    have hl := mem_ball.mp h
    omega

theorem uniform {α : Type v} [Finite α] (f : α → ℕ) : ∃ n, ∀ a, f a ≤ n := by
  let _ := Fintype.ofFinite α
  exact ⟨Finset.univ.sup f,fun a => Finset.le_sup (f := f) (Finset.mem_univ _)⟩

theorem bounded {α : Type v} [Finite α] (P : α → ℕ → Prop)
    (hm : ∀ a, Monotone (P a)) (he : ∀ a, ∃ n, P a n) : ∃ n, ∀ a, P a n := by
  choose f hf using he
  obtain ⟨n,hn⟩ := uniform f
  exact ⟨n,fun a => hm a (hn a) (hf a)⟩

theorem finite_near (h : A.Finite) (hb : B.Nonempty) : ∃ n, ∀ a ∈ A, R.Near B n a := by
  obtain ⟨b,hb⟩ := hb
  let _ := h.to_subtype
  obtain ⟨n,hn⟩ := uniform (fun a : A => R.gap a.val b)
  exact ⟨n,fun a ha => ⟨b,hb,hn ⟨a,ha⟩⟩⟩

end Parafree.Special.Graph

end
