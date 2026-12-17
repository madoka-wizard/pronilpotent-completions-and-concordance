module

public import Parafree.Peaks
import Lean.Elab.Tactic.Omega

/-!
# Detecting the identity by shortening paths

Either an edge path can be shortened preserving both products, or
every peak of its vector can be exposed at the front of the path by
commuting squares. In the latter case a nonempty path has a peak.
-/

@[expose] public section

namespace Parafree.Special

universe u v

variable {α V : Type u} [Finite α] {G : Type v} [Group G]
  {C : Complex α V} {a : Weight α V G}

def Begins (C : Complex α V) (a : Weight α V G) (x z : V)
    (g : G) (h : Moves α) (n : ℕ) (d : Dir α) : Prop :=
  ∃ (y : V) (g' : G) (h' : Moves α) (m : ℕ), C.edge x d y ∧
    g = a x d y * g' ∧ h = C.matrix x d y * h' ∧ m + 1 = n ∧
    Walk C a C.matrix y z g' h' m

structure Exposed (C : Complex α V) (a : Weight α V G) (x z : V)
    (g : G) (h : Moves α) (n : ℕ) : Prop where
  positive : ∀ i, 0 < h.val 1 i
  exists_peak : 0 < n → ∃ d, C.graph.Peak (h.val 1) d
  begins : ∀ d, C.graph.Peak (h.val 1) d → Begins C a x z g h n d

variable {x y z : V} {g : G} {h : Moves α} {n : ℕ} {d e : Dir α}

theorem Begins.cancel (ha : Flat C a) (edge : C.edge x d y)
    (hb : Begins C a y z g h n (flip d)) :
    ∃ m < n+1, Walk C a C.matrix x z (a x d y * g) (C.matrix x d y * h) m := by
  obtain ⟨x',g',h',m,hr,rfl,rfl,rfl,p⟩ := hb
  have he := C.unique (C.reverse edge) hr
  subst x'
  rw [← mul_assoc, ha.reverse edge, one_mul, ← mul_assoc, C.matrix_flat.reverse edge, one_mul]
  exact ⟨m,by omega,p⟩

theorem Begins.commute (ha : Flat C a) (edge : C.edge x d y)
    (adj : C.graph.adj d.1 e.1) (hb : Begins C a y z g h n e) :
    Begins C a x z (a x d y * g) (C.matrix x d y * h) (n+1) e := by
  obtain ⟨t,g',h',m,he,rfl,rfl,rfl,p⟩ := hb
  obtain ⟨v,hv,ht⟩ := C.square edge he adj
  refine ⟨v,_,_,_,hv,?_,?_,rfl,.cons ht p⟩
  · rw [← mul_assoc, ha.square edge he adj hv ht, mul_assoc]
  · rw [← mul_assoc, C.matrix_flat.square edge he adj hv ht, mul_assoc]

theorem Exposed.cons (ha : Flat C a) (edge : C.edge x d y)
    (p : Walk C a C.matrix y z g h n) (hp : Exposed C a y z g h n)
    (hn : ¬ C.graph.Peak (h.val 1) (flip d)) :
    Exposed C a x z (a x d y * g) (C.matrix x d y * h) (n+1) := by
  obtain ⟨hpos,hpeak,hrest⟩ := C.graph.step_increases hp.positive hn
  refine ⟨hpos, fun _ => ⟨d,hpeak⟩, ?_⟩
  intro i hi
  rcases hrest i hi with rfl | ⟨hadj,hi'⟩
  · exact ⟨y,g,h,n,edge,rfl,rfl,rfl,p⟩
  · exact (hp.begins i hi').commute ha edge hadj

theorem Walk.shorten_or_exposed (p : Walk C a C.matrix x z g h n) (ha : Flat C a) :
    (∃ m < n, Walk C a C.matrix x z g h m) ∨ Exposed C a x z g h n := by
  induction p with
  | nil x =>
    refine Or.inr ⟨fun _ => (show (0 : ℤ) < 1 by decide), ?_, ?_⟩
    · exact fun hn => (Nat.lt_irrefl _ hn).elim
    · exact fun i hi => (C.graph.no_peak_one i hi).elim
  | @cons x y z d g h n edge p ih =>
    rcases ih with ⟨m,hm,q⟩ | he
    · exact Or.inl ⟨m+1,Nat.succ_lt_succ hm,.cons edge q⟩
    by_cases hn : C.graph.Peak (h.val 1) (flip d)
    · exact Or.inl ((he.begins _ hn).cancel ha edge)
    · exact Or.inr (he.cons ha edge p hn)

theorem Walk.trivial_of_matrix_one (p : Walk C a C.matrix x z g h n)
    (ha : Flat C a) (hh : h = 1) : g = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases p.shorten_or_exposed ha with ⟨m,hm,q⟩ | he
    · exact ih m hm q
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases p; rfl
    obtain ⟨i,hi⟩ := he.exists_peak hn
    subst h
    exact (C.graph.no_peak_one i hi).elim

theorem Model.faithful {G : Type u} [Group G] (M : Model G α V) :
    ∃ f : G →* Moves α, Function.Injective f := by
  obtain ⟨f,hf⟩ := M.universal (Moves α) M.space.matrix M.space.matrix_flat
  refine ⟨f,(injective_iff_map_eq_one f).mpr ?_⟩
  intro g hg
  obtain ⟨n,p⟩ := M.generates g
  obtain ⟨h,q⟩ := p.changeWeights M.space.matrix
  exact q.trivial_of_matrix_one M.flat ((hf q).symm.trans hg)

end Parafree.Special
