module

public import Parafree.CoxFiniteness
import Lean.Elab.Tactic.Omega

/-!
# Clique subgroups have uniformly bounded diameter
-/

@[expose] public section

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)


def Clique (D : Set S) : Prop := ∀ ⦃a⦄, a ∈ D → ∀ ⦃b⦄, b ∈ D → a ≠ b → R.adj a b

def neighbours (D : Set S) (F : Set R.Wall) : Set S :=
  {a | a ∈ D ∧ ∀ h ∈ F, R.adj a h.lab}

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

variable {A B : Set R.Cox} {r : R.Cox} {n j : ℕ}


theorem Clique.mono (h : R.Clique E) (hd : D ⊆ E) : R.Clique D :=
  fun _ ha _ hb => h (hd ha) (hd hb)

theorem Clique.star (h : R.Clique D) (ha : a ∈ D) : D ⊆ R.star a := by
  intro b hb
  by_cases e : b = a
  · exact Or.inl e
  exact Or.inr (h ha hb (Ne.symm e))

theorem Clique.inj (hD : R.Clique D) (hy : x⁻¹*y ∈ R.par D) :
    Set.InjOn Wall.lab (R.cuts x y) := by
  intro h hh k hk he
  obtain ⟨p,hp,e,_⟩ := encounter hh
  obtain ⟨q,hq,f,_⟩ := encounter hk
  have hp' := par_of_cuts (D := D) fun _ ha => cuts_par (hp.left ha) hy
  have hq' := par_of_cuts (D := D) fun _ ha => cuts_par (hq.left ha) hy
  have ht := R.par_mono (hD.star (cuts_par hk hy))
    (residue_pair (mem_residue.mpr hp') (mem_residue.mpr hq'))
  rw [he] at e
  exact e.symm.trans (((R.wall_eq p q _).mpr ht).trans f)

theorem Clique.bound [Finite S] (hD : R.Clique D) (hy : x⁻¹*y ∈ R.par D) :
    R.gap x y ≤ Nat.card S := by
  rw [gap,← (hD.inj hy).ncard_image]
  exact Set.ncard_le_card _

theorem Clique.cuts [Finite S] (hD : R.Clique D)
    (hy : ∀ h ∈ R.cuts x y, h.lab ∈ D) : R.gap x y ≤ Nat.card S :=
  hD.bound (par_of_cuts hy)

theorem Clique.comm (hD : R.Clique D) (hx : x ∈ R.par D) (hy : y ∈ R.par D) :
    x*y = y*x := by
  apply R.par_induction (P := fun z => z*y = y*z) hx
  · rw [one_mul,mul_one]
  intro z hz i hi
  rw [mul_assoc,R.star_comm i (R.par_mono (hD.star hi) hy),← mul_assoc,hz,mul_assoc]

theorem Clique.square (hD : R.Clique D) (hx : x ∈ R.par D) : x*x = 1 := by
  have hh : ∀ z ∈ R.par D, z*z = 1 := by
    intro z hz
    have := R.par_induction (P := fun a => a ∈ R.par D ∧ a*a = 1) hz
      ⟨Subgroup.one_mem _,one_mul _⟩ (by
        rintro t ⟨ht,he⟩ i hi
        refine ⟨Subgroup.mul_mem _ ht (R.generator hi),?_⟩
        rw [mul_assoc t,← mul_assoc (R.gen i),
            hD.comm (R.generator hi) ht,mul_assoc t,R.gen_mul,mul_one,he])
    exact this.2
  exact hh x hx

end Parafree.Special.Graph

end

/-!
## Controlling distance from one half of an interval
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

variable {A B : Set R.Cox} {r : R.Cox} {n j : ℕ}


variable {w : R.Cox} {F : Set R.Wall}

theorem between_two (he : R.Bet x p y)
    (hx : R.Near (R.interval x p) n w) (hy : R.Near (R.interval y p) j w) :
    R.gap w p ≤ n+j := by
  obtain ⟨q,hq,h₁⟩ := hx
  obtain ⟨r,hr,h₂⟩ := hy
  change R.Bet x q p at hq
  change R.Bet y r p at hr
  have hh : R.cuts w p ⊆ R.cuts w q ∪ R.cuts w r := by
    intro k hk
    by_cases h : R.side x k = R.side p k
    · exact Or.inl (fun g => hk ((g.trans (hq k h).symm).trans h))
    have h' : R.side y k = R.side p k := by
      by_contra hn
      exact h (he k (bit h hn))
    exact Or.inr (fun g => hk ((g.trans (hr k h').symm).trans h'))
  exact (Set.ncard_le_ncard hh ((cuts_finite _ _).union (cuts_finite _ _))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add h₁ h₂))

theorem half_bound [Finite S] (hD : x⁻¹*w ∈ R.par D)
    (hc : R.Clique (R.neighbours D F))
    (hf : F ⊆ R.cuts x w)
    (hl : ∀ h ∈ F, R.side x h = R.side z h)
    (hr : ∀ h ∈ F, R.side p h = R.side w h) :
    R.Near (R.interval x p) (R.gap w z + Nat.card S) w := by
  obtain ⟨q,hq⟩ := (solid_interval x p).gate ⟨x,bet_start _ _⟩ w
  obtain ⟨r,hr'⟩ := (solid_interval w z).gate ⟨w,bet_start _ _⟩ q
  refine ⟨q,hq.mem,(R.gap_triangle w r q).trans (Nat.add_le_add ?_ ?_)⟩
  · have hh : R.Bet w r z := hr'.mem
    exact hh.add ▸ Nat.le_add_right _ _
  apply hc.cuts
  intro k hk
  have h₁ : k ∈ R.cuts q w := (hr'.bet w (bet_start _ _)).left (Ne.symm hk)
  have h₂ : k ∈ R.cuts q z := (hr'.bet z (bet_end _ _)).left (Ne.symm hk)
  have h₃ : k ∈ R.cuts x w := Ne.symm ((hq.bet x (bet_start _ _)).left (Ne.symm h₁))
  have h₄ : k ∈ R.cuts p w := Ne.symm ((hq.bet p (bet_end _ _)).left (Ne.symm h₁))
  have h₅ : k ∈ R.cuts x z := fun e => h₂ ((bit h₁ h₃).trans e)
  exact ⟨cuts_par h₃ hD,fun h hh => crossing h₅ h₄ (hl _ hh) (hr _ hh)
    (show h ∈ R.cuts x p from fun e => hf hh (e.trans (hr _ hh)))⟩

theorem half_end (hd : R.gap w x ≤ n) (p : R.Cox) :
    R.Near (R.interval x p) n w := ⟨x,bet_start _ _,hd⟩

end Parafree.Special.Graph

end

/-!
## Ordered families of separating walls
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)


structure Barrier (F : Set R.Wall) (x y : R.Cox) : Prop where
  exists_mem : F.Nonempty
  split : F ⊆ R.cuts x y

def Agrees (F : Set R.Wall) (x y : R.Cox) : Prop :=
  ∀ h ∈ F, R.side x h = R.side y h

structure Next (F H : Set R.Wall) (x y z : R.Cox) : Prop where
  first : R.Agrees F y z
  second : R.Agrees H x y
  far : ∀ h ∈ F, ∀ k ∈ H, ¬ R.adj h.lab k.lab

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

variable {A B : Set R.Cox} {r : R.Cox} {n j : ℕ}

variable {w : R.Cox} {F H : Set R.Wall}


theorem agrees_self (F : Set R.Wall) (x : R.Cox) : R.Agrees F x x := fun _ _ => rfl

theorem Agrees.sym (h : R.Agrees F x y) : R.Agrees F y x := fun _ h' => (h _ h').symm

theorem Agrees.trans (h : R.Agrees F x y) (h' : R.Agrees F y z) :
    R.Agrees F x z := fun _ hx => (h _ hx).trans (h' _ hx)

theorem Barrier.sym (h : R.Barrier F x y) : R.Barrier F y x :=
  ⟨h.exists_mem,fun _ e => Ne.symm (h.split e)⟩

theorem Barrier.extend (h : R.Barrier F x y)
    (hl : R.Agrees F p x) (hr : R.Agrees F y q) : R.Barrier F p q :=
  ⟨h.exists_mem,fun _ hh e => h.split hh
    (((hl _ hh).symm.trans e).trans (hr _ hh).symm)⟩

theorem Barrier.ne (h : R.Barrier F x y) : x ≠ y := by
  obtain ⟨k,hk⟩ := h.exists_mem
  intro e
  exact h.split hk (congrArg (fun w => R.side w k) e)

theorem Next.sym (h : R.Next F H x y z) : R.Next H F z y x :=
  ⟨h.second.sym,h.first.sym,fun _ hk _ hh e => h.far _ hh _ hk (R.sym e)⟩

theorem Next.order (hn : R.Next F H x y z) (hf : R.Barrier F x y)
    (hh : R.Barrier H y z) (w : R.Cox) :
    R.Agrees F w y ∨ R.Agrees H w y := by
  apply or_iff_not_imp_right.mpr
  intro he
  have h' : ∃ k ∈ H, R.side w k ≠ R.side y k := by
    by_contra ht
    exact he (fun k hk => of_not_not fun h => ht ⟨k,hk,h⟩)
  obtain ⟨k,hk,h⟩ := h'
  intro u hu
  have he' : R.side w k = R.side z k := bit h (Ne.symm (hh.split hk))
  exact (nested (hn.far _ hu _ hk) (hf.split hu) (hn.second k hk)
    (hh.split hk) he').trans (hn.first u hu).symm

theorem Next.advance (hn : R.Next F H x y z) (hf : R.Barrier F x y)
    (hh : R.Barrier H y z) (ha : R.Agrees H w z) : R.Agrees F w y := by
  refine (hn.order hf hh w).resolve_right ?_
  intro he
  obtain ⟨k,hk⟩ := hh.exists_mem
  exact hh.split hk ((he _ hk).symm.trans (ha _ hk))

end Parafree.Special.Graph

end

/-!
## Persistence of ordered walls along a chain
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)


structure Chain (v : ℕ → R.Cox) (f : ℕ → Set R.Wall) (n : ℕ) : Prop where
  barrier : ∀ i < n, R.Barrier (f i) (v i) (v (i+1))
  next : ∀ i, i+1 < n →
    R.Next (f i) (f (i+1)) (v i) (v (i+1)) (v (i+2))

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

variable {A B : Set R.Cox} {r : R.Cox} {n j : ℕ}

variable {w : R.Cox} {F H : Set R.Wall}

variable {v : ℕ → R.Cox} {f : ℕ → Set R.Wall} {i t bnd : ℕ}


theorem Chain.left (h : R.Chain v f n) (hi : i < n) (hj : j ≤ i) :
    R.Agrees (f i) (v j) (v i) := by
  induction i with
  | zero =>
    have : j = 0 := by omega
    rw [this]; exact agrees_self _ _
  | succ i ih =>
    by_cases he : j = i + 1
    · rw [he]; exact agrees_self _ _
    exact (h.next _ hi).sym.advance (h.barrier _ hi).sym
      (h.barrier i (by omega)).sym (ih (by omega) (by omega))

theorem Chain.right (h : R.Chain v f n) (hi : i < j) (hj : j ≤ n) :
    R.Agrees (f i) (v j) (v (i+1)) := by
  induction d : j - i using Nat.strong_induction_on generalizing i with
  | h d ih =>
    by_cases he : j = i + 1
    · rw [he]; exact agrees_self _ _
    exact (h.next i (by omega)).advance (h.barrier i (by omega))
      (h.barrier (i+1) (by omega)) (ih (j-(i+1)) (by omega) (by omega) rfl)

theorem Chain.cut (h : R.Chain v f n) (hi : i < n) :
    R.Barrier (f i) (v 0) (v n) :=
  (h.barrier _ hi).extend (h.left hi (Nat.zero_le _)) (h.right hi le_rfl).sym

theorem Chain.ne (h : R.Chain v f n) (hn : 0 < n) : v 0 ≠ v n := (h.cut hn).ne

theorem Chain.stop (h : R.Chain v f n) (w : R.Cox) :
    ∃ i ≤ n, (∀ j < i, R.Agrees (f j) w (v (j+1))) ∧
      (i+1 < n → R.Agrees (f (i+1)) w (v (i+1))) := by
  have he : ∃ i, i = n ∨ ¬ R.Agrees (f i) w (v (i+1)) := ⟨n,Or.inl rfl⟩
  let i := Nat.find he
  refine ⟨i,Nat.find_min' he (Or.inl rfl),?_,?_⟩
  · intro j hj
    exact of_not_not fun hn => Nat.find_min he hj (Or.inr hn)
  intro hi
  refine ((h.next _ hi).order (h.barrier i (by omega)) (h.barrier _ hi) w).resolve_left ?_
  exact (Nat.find_spec he).resolve_left (show i ≠ n by omega)

end Parafree.Special.Graph

end

/-!
## A uniform interval estimate for chains of barriers
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)


structure Corridor (D : Set S) (bnd : ℕ) (v : ℕ → R.Cox) (f : ℕ → Set R.Wall)
    (n : ℕ) : Prop extends R.Chain v f n where
  labels : ∀ i ≤ n, v i ∈ R.residue (v 0) D
  link : ∀ i < n, R.Clique (R.neighbours D (f i))
  bound : ∀ i < n, R.gap (v i) (v (i+1)) ≤ bnd

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

variable {A B : Set R.Cox} {r : R.Cox} {n j : ℕ}

variable {w : R.Cox} {F H : Set R.Wall}

variable {v : ℕ → R.Cox} {f : ℕ → Set R.Wall} {i t bnd : ℕ}


variable [Finite S]

theorem Corridor.before (h : R.Corridor D bnd v f n) (hi : i ≤ n)
    (he : ∀ j < i, R.Agrees (f j) w (v (j+1))) :
    R.Near (R.interval (v 0) w) (bnd + Nat.card S) (v i) := by
  cases i with
  | zero => exact half_end (by simp) w
  | succ i =>
    have hh := h.barrier i hi
    have hl := h.toChain.left hi (Nat.zero_le _)
    have hw := half_bound (mem_residue.mp (h.labels _ hi)) (h.link i hi)
      (hh.extend hl (agrees_self _ _)).split hl (he i (by omega))
    rw [R.gap_comm (v (i+1))] at hw
    exact hw.mono (Nat.add_le_add_right (h.bound _ hi) _)

theorem Corridor.after (h : R.Corridor D bnd v f n) (hi : i ≤ n)
    (he : i+1 < n → R.Agrees (f (i+1)) w (v (i+1))) :
    R.Near (R.interval (v n) w) (bnd + bnd + Nat.card S) (v i) := by
  by_cases hn : i+1 < n
  · have hh := (h.barrier (i+1) hn).sym
    have hl := h.toChain.right hn le_rfl
    have hr := h.toChain.left hn (show i ≤ i+1 by omega)
    have hd := residue_pair (h.labels n le_rfl) (h.labels i hi)
    have hw := half_bound hd (h.link (i+1) hn)
      (hh.extend hl hr.sym).split hl ((he hn).trans hr.sym)
    exact hw.mono (Nat.add_le_add_right
      ((R.gap_triangle _ (v (i+1)) _).trans
        (Nat.add_le_add (h.bound _ (by omega)) (h.bound _ hn))) _)
  apply half_end
  by_cases he : i = n
  · rw [he,R.gap_self];omega
  have hh := h.bound i (by omega)
  rw [show i+1 = n by omega] at hh
  omega

theorem Corridor.near (h : R.Corridor D bnd v f n) (ha : ∀ i ≤ n, v i ∈ A)
    (he : R.Bet (v 0) w (v n)) :
    R.Near A (bnd + Nat.card S + (bnd + bnd + Nat.card S)) w := by
  obtain ⟨i,hi,hl,hr⟩ := h.toChain.stop w
  refine ⟨v i,ha _ hi,?_⟩
  rw [R.gap_comm]
  exact between_two he (h.before hi hl) (h.after hi hr)

end Parafree.Special.Graph

end

/-!
## A local criterion for an injective quasiconvex layer
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)


structure Layer {α : Type v} (g : α → R.Cox) (bnd : ℕ) : Prop where
  cover : ∀ a b, a ≠ b → (g a ≠ g b ∧ R.gap (g a) (g b) ≤ bnd) ∨
    ∃ (D : Set S) (v : ℕ → R.Cox) (f : ℕ → Set R.Wall) (n : ℕ), 0 < n ∧
      R.Corridor D bnd v f n ∧ (∀ i ≤ n, v i ∈ Set.range g) ∧ v 0 = g a ∧ v n = g b

def layerBound (S : Type u) (bnd : ℕ) := bnd + Nat.card S + (bnd + bnd + Nat.card S)

variable {R} {α : Type v} {g : α → R.Cox} {bnd n : ℕ}

theorem Layer.inj (h : R.Layer g bnd) : Function.Injective g := by
  intro a b he
  by_contra hn
  rcases h.cover a b hn with h|⟨D,v,f,n,hp,hc,_,hx,hy⟩
  · exact h.1 he
  exact hc.toChain.ne hp ((hx.trans he).trans hy.symm)

theorem Layer.qc [Finite S] (h : R.Layer g bnd) :
    R.QC (Set.range g) (layerBound S bnd) := by
  rintro _ x _ ⟨a,rfl⟩ ⟨b,rfl⟩ he
  by_cases hn : a = b
  · subst b
    rw [← cuts_ext (fun k => he k rfl)]
    exact ⟨g a,⟨a,rfl⟩,by simp⟩
  rcases h.cover a b hn with hb|⟨D,v,f,n,_,hc,ha,hx,hy⟩
  · refine ⟨g a,⟨a,rfl⟩,?_⟩
    rw [R.gap_comm]
    have := he.add
    have := hb.2
    unfold layerBound
    omega
  rw [← hx,← hy] at he
  exact hc.near ha he

theorem QC.move {A B : Set R.Cox} (h : R.QC A n)
    (t : R.Cox) (hf : ∀ x ∈ A, t*x ∈ B) (hb : ∀ x ∈ B, t⁻¹*x ∈ A) :
    R.QC B n := by
  intro x y z hx hz he
  have hh := (h (hb _ hx) (hb _ hz) (he.translate t⁻¹)).move t hf
  rwa [mul_inv_cancel_left] at hh

end Parafree.Special.Graph

end
