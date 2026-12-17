module

public import Parafree.HmlAvoid
import Lean.Elab.Tactic.Omega

/-!
# A single transfinite recursion for all primes and for the reserved classes
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Simultaneous

open Cardinal Family

variable {A : Type} [AddCommGroup A] {z : Bits → A}

def Covers (L : Submodule ℤ A) (p : ℕ) (a x : A) : Prop :=
  a ∈ (L ⊔ Submodule.span ℤ {x}) ⊔ multiples A p

/-- If the request has already been met, select an unrestricted new vector. -/
theorem Sparse.step [IsAddTorsionFree A] (hz : Sparse z) {U L : Submodule ℤ A}
    (hu : #U < continuum) (hl : #L < continuum) (p : Nat.Primes) (a : A) :
    ∃ x : A, Fresh U L x ∧ Covers L p.val a x := by
  by_cases ha : a ∈ L ⊔ multiples A p.val
  · obtain ⟨s,hs⟩ := hz.avoid hu hl 0 (m := 1) one_ne_zero
      (fun q _ hn => (hn (Nat.coprime_one_right _)).elim)
    refine ⟨_,hs,?_⟩
    have hl' : L ≤ L ⊔ Submodule.span ℤ {0 + (1:ℕ) • z s} := le_sup_left
    exact (sup_le_sup_right hl' (multiples A p.val)) ha
  have ht (q : ℕ) (hq : q.Prime) (hn : ¬ q.Coprime p.val) :
      a ∉ L ⊔ multiples A q := by
    have he := not_not.mp (mt (Nat.coprime_primes hq p.property).mpr hn)
    rwa [he]
  obtain ⟨s,hs⟩ := hz.avoid hu hl a p.property.ne_zero ht
  refine ⟨_,hs,Submodule.mem_sup.mpr ⟨a + p.val • z s,
    (le_sup_right (a := L)) (Submodule.mem_span_singleton_self _),-(p.val • z s),
    Submodule.neg_mem _ (mult_mem _ _),?_⟩⟩
  abel

variable {I : Type} [LinearOrder I]

def past (i : I) (f : ∀ j, j < i → A) (J : Set I) : Submodule ℤ A :=
  Submodule.span ℤ {a | ∃ (j : I) (h : j < i), j ∈ J ∧ f j h = a}

theorem past_small {i : Index} (f : ∀ j, j < i → A) (J : Set Index) :
    #(past i f J) < continuum := by
  let g : Set.Iio i → A := fun j => f j j.property
  apply span_small
  refine lt_of_le_of_lt (mk_le_mk_of_subset (t := Set.range g) ?_)
    (lt_of_le_of_lt mk_range_le ((mk_Iio_lt i (by
      rw [index_size]
      exact (Ordinal.type_toType _).symm)).trans_eq index_size))
  rintro _ ⟨j,hj,_,rfl⟩
  exact ⟨⟨j,hj⟩,rfl⟩

def earlier (w : I → A) (i : I) (J : Set I) : Submodule ℤ A :=
  past i (fun j _ => w j) J

theorem earlier_le {w : I → A} {i : I} {J : Set I} {L : Submodule ℤ A}
    (h : ∀ j < i, j ∈ J → w j ∈ L) : earlier w i J ≤ L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,hJ,rfl⟩
  exact h _ hj hJ

theorem mem_earlier {w : I → A} {i j : I} {J : Set I} (h : j < i) (hJ : j ∈ J) :
    w j ∈ earlier w i J := Submodule.subset_span ⟨_,h,hJ,rfl⟩

def Meets (w : I → A) (J : Set I) (d : I → Nat.Primes × A) : Prop :=
  ∀ i, Fresh (earlier w i Set.univ) (earlier w i J) (w i) ∧
    Covers (earlier w i J) (d i).1.val (d i).2 (w i)

/-- The set `J` indexes the free subgroup. Indices outside `J` are reserved
to give a lower bound for the cardinality of the quotient. -/
theorem Sparse.recursion [IsAddTorsionFree A] (hz : Sparse z) (J : Set Index) (d : Index → Nat.Primes × A) :
    ∃ w : Index → A, Meets w J d := by
  have h (i : Index) (f : ∀ j, j < i → A) :=
    hz.step (past_small f Set.univ) (past_small f J) (d i).1 (d i).2
  let F (i : Index) (f : ∀ j, j < i → A) := (h i f).choose
  let w := wellFounded_lt.fix (C := fun _ : Index => A) F
  have eq (i : Index) : w i = F i (fun j _ => w j) := WellFounded.fix_eq _ _ i
  refine ⟨w,fun i => ?_⟩
  rw [eq i]
  exact (h i (fun j _ => w j)).choose_spec

theorem schedule (ha : #A ≤ continuum) :
    ∃ (J : Set Index) (d : Index → Nat.Primes × A) (r : Index → Index),
      #J = continuum ∧ Function.Injective r ∧ (∀ i, r i ∉ J) ∧
      ∀ p : Nat.Primes, ∀ a : A, ∃ i ∈ J, d i = (p,a) := by
  classical
  have he : #(Index × Bool) ≤ #Index := by
    rw [index_size]
    exact mk_times uncountable.le index_size.le
      (lt_of_le_of_lt mk_le_aleph0 uncountable).le
  obtain ⟨e⟩ := (le_def _ _).mp he
  let b := fun i : Index => e (i,true)
  let r := fun i : Index => e (i,false)
  have hb : Function.Injective b := fun _ _ h => congrArg Prod.fst (e.injective h)
  have hr : Function.Injective r := fun _ _ h => congrArg Prod.fst (e.injective h)
  have hs : #(Nat.Primes × A) ≤ #Index := by
    rw [index_size]
    exact mk_times uncountable.le (mk_le_aleph0.trans uncountable.le) ha
  obtain ⟨u⟩ := (le_def _ _).mp hs
  have : Nonempty Nat.Primes := ⟨⟨2,Nat.prime_two⟩⟩
  obtain ⟨d,hd⟩ := (hb.comp u.injective).hasLeftInverse
  refine ⟨Set.range b,d,r,?_,hr,?_,fun p a => ⟨b (u (p,a)),⟨_,rfl⟩,hd _⟩⟩
  · exact (mk_congr (Equiv.ofInjective b hb).symm).trans index_size
  · rintro i ⟨j,hj⟩
    exact (by decide : true ≠ false) (congrArg Prod.snd (e.injective hj))

end Parafree.Pro.Homology.Simultaneous
