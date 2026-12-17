module

public import Parafree.CoxCuts
public import Mathlib.Data.List.Nodup
import Lean.Elab.Tactic.Omega

/-!
# Word distance is the number of separating walls
-/

@[expose] public section

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

def gap (x y : R.Cox) := (R.cuts x y).ncard

@[simp] theorem gap_self (x : R.Cox) : R.gap x x = 0 := by simp [gap]

theorem gap_comm (x y : R.Cox) : R.gap x y = R.gap y x := by rw [gap,gap,R.cuts_symm]

theorem gap_triangle (x y z : R.Cox) : R.gap x z ≤ R.gap x y + R.gap y z :=
  (Set.ncard_le_ncard (R.cuts_triangle x y z) ((cuts_finite _ _).union (cuts_finite _ _))).trans
    (Set.ncard_union_le _ _)

@[simp] theorem gap_gen (x : R.Cox) (a : S) : R.gap x (x * R.gen a) = 1 := by
  rw [gap,R.cuts_step,Set.ncard_singleton]

theorem gap_read (x : R.Cox) (l : List S) : R.gap x (x * R.read l) ≤ l.length := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [R.read_cons,← mul_assoc,List.length_cons,Nat.add_comm]
    exact (R.gap_triangle _ (x*R.gen a) _).trans (Nat.add_le_add (R.gap_gen _ _).le (ih _))

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

theorem Geo.length (g : R.Geo x l) : R.gap x (x * R.read l) = l.length := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hn,hg⟩ := Geo.cons.mp g
    have hh : R.cuts x (x * R.read (a::l)) =
        insert (R.wall x a) (R.cuts (x * R.gen a) (x*R.gen a*R.read l)) := by
      rw [g.range,hg.range]
      ext
      exact List.mem_cons
    have hne := mt (hg.cuts (h := R.wall x a)).mp hn
    rw [gap,hh,Set.ncard_insert_of_notMem hne (cuts_finite _ _),List.length_cons,← ih hg]
    rfl

theorem geo_of_length (h : R.gap x (x * R.read l) = l.length) : R.Geo x l := by
  by_contra hn
  obtain ⟨m,hm,hl⟩ := erase_pair hn
  have hh := R.gap_read x m
  rw [hm,h] at hh
  exact hl.not_ge hh

theorem gap_zero (h : R.gap x y = 0) : x = y := by
  obtain ⟨l,rfl,hg⟩ := geodesic x y
  rw [hg.length] at h
  rw [List.length_eq_zero_iff.mp h,R.read_nil,mul_one]

theorem cuts_ext (h : ∀ w, R.side x w = R.side y w) : x = y := by
  apply gap_zero
  have he : R.cuts x y = ∅ := by ext; simp [cuts,h]
  rw [gap,he,Set.ncard_empty]

theorem gap_right_le (t x y : R.Cox) : R.gap (t*x) (t*y) ≤ R.gap x y := by
  obtain ⟨l,rfl,hg⟩ := geodesic x y
  rw [← mul_assoc,hg.length]
  exact R.gap_read _ _

theorem gap_left (t x y : R.Cox) : R.gap (t*x) (t*y) = R.gap x y := by
  apply le_antisymm (gap_right_le _ _ _)
  simpa only [inv_mul_cancel_left] using gap_right_le t⁻¹ (t*x) (t*y)

theorem Geo.translate (g : R.Geo x l) (t : R.Cox) : R.Geo (t*x) l := by
  apply geo_of_length
  rw [mul_assoc,gap_left,g.length]

end Parafree.Special.Graph

end

/-!
## Intervals in the Cayley graph
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

def Bet (x y z : R.Cox) : Prop := ∀ h : R.Wall, R.side x h = R.side z h → R.side x h = R.side y h

theorem bit {b c a : Bool} (h : b ≠ a) (k : c ≠ a) : b = c := by
  cases b <;> cases c <;> cases a <;> simp_all

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

theorem Bet.sym (hb : R.Bet x y z) : R.Bet z y x := fun i he => he.trans (hb i he.symm)

theorem Bet.left (h : R.Bet x y z) : R.cuts x y ⊆ R.cuts x z :=
  fun i hi e => hi (h i e)

theorem Bet.right (h : R.Bet x y z) : R.cuts y z ⊆ R.cuts x z := by
  rw [R.cuts_symm y,R.cuts_symm x]
  exact h.sym.left

theorem Bet.disjoint (h : R.Bet x y z) : Disjoint (R.cuts x y) (R.cuts y z) := by
  rw [Set.disjoint_left]
  intro w ha hb
  exact ha (h w (bit ha (Ne.symm hb)))

theorem Bet.union (h : R.Bet x y z) : R.cuts x z = R.cuts x y ∪ R.cuts y z :=
  Set.Subset.antisymm (R.cuts_triangle _ _ _) (Set.union_subset h.left h.right)

theorem Bet.add (h : R.Bet x y z) : R.gap x z = R.gap x y + R.gap y z := by
  rw [gap,h.union,Set.ncard_union_eq h.disjoint (cuts_finite _ _) (cuts_finite _ _)]
  rfl

theorem Bet.left_trans (h : R.Bet x y z) (hp : R.Bet x p y) : R.Bet x p z :=
  fun w he => hp w (h w he)

theorem Bet.right_trans (h : R.Bet x y z) (hp : R.Bet y p z) : R.Bet x p z :=
  (h.sym.left_trans hp.sym).sym

theorem geo_nodup (x : R.Cox) (hl : l.Nodup) : R.Geo x l := by
  have hh : ((R.trace x l).map Wall.lab).Nodup := by rwa [R.trace_lab]
  exact List.Nodup.of_map _ hh

theorem Geo.first (g : R.Geo x (l++m)) : R.Geo x l := by
  rw [Geo,R.trace_append,List.nodup_append] at g
  exact g.1

theorem Geo.last (g : R.Geo x (l++m)) : R.Geo (x*R.read l) m := by
  rw [Geo,R.trace_append,List.nodup_append] at g
  exact g.2.1

theorem Geo.bet (g : R.Geo x (l++m)) :
    R.Bet x (x * R.read l) (x * R.read (l++m)) := by
  intro w e
  by_contra hn
  have hh : w ∈ R.cuts x (x*R.read l) := hn
  have ht : w ∈ R.cuts (x*R.read l) (x*R.read l*R.read m) := by
    rw [R.mem_cuts,mul_assoc,← R.read_append,← e]
    exact Ne.symm hn
  have hd := g.first.cuts.mp hh
  have he := g.last.cuts.mp ht
  rw [Geo,R.trace_append,List.nodup_append] at g
  exact g.2.2 _ hd _ he rfl

theorem bet_of_add (h : R.gap x z = R.gap x y + R.gap y z) : R.Bet x y z := by
  obtain ⟨l,rfl,hl⟩ := geodesic x y
  obtain ⟨m,rfl,hm⟩ := geodesic (x*R.read l) z
  rw [hl.length,hm.length,mul_assoc,← R.read_append,← List.length_append] at h
  rw [mul_assoc,← R.read_append]
  exact (geo_of_length h).bet

theorem Bet.translate (h : R.Bet x y z) (t : R.Cox) : R.Bet (t*x) (t*y) (t*z) :=
  bet_of_add (by rw [gap_left,gap_left,gap_left,h.add])

theorem Bet.antisymm (h : R.Bet x y z) (k : R.Bet x z y) : y = z := by
  apply gap_zero
  have h₁ := h.add
  have h₂ := k.add
  omega

end Parafree.Special.Graph

end

/-!
## Parabolic residues and removing a first wall
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

theorem Geo.of_label (hg : R.Geo x l) (ha : a ∈ l) :
    ∃ h ∈ R.cuts x (x * R.read l), h.lab = a := by
  have hh : a ∈ (R.trace x l).map Wall.lab := by rwa [R.trace_lab]
  obtain ⟨h,hh,he⟩ := List.mem_map.mp hh
  exact ⟨h,hg.cuts.mpr hh,he⟩

theorem cuts_par (hh : h ∈ R.cuts x y) (hy : x⁻¹*y ∈ R.par D) : h.lab ∈ D := by
  obtain ⟨l,hl,he⟩ := R.mem_par.mp hy
  have e : x * R.read l = y := by rw [he,mul_inv_cancel_left]
  exact hl _ (lab_mem (e.symm ▸ hh))

theorem par_of_cuts (hh : ∀ h ∈ R.cuts x y, h.lab ∈ D) : x⁻¹*y ∈ R.par D := by
  obtain ⟨l,rfl,hg⟩ := geodesic x y
  rw [inv_mul_cancel_left]
  refine ⟨l,?_,rfl⟩
  intro a ha
  obtain ⟨h,hw,rfl⟩ := hg.of_label ha
  exact hh h hw

theorem par_iff_cuts : x⁻¹*y ∈ R.par D ↔ ∀ h ∈ R.cuts x y, h.lab ∈ D :=
  ⟨fun hy _ hh => cuts_par hh hy,par_of_cuts⟩

theorem carrier (h : R.Wall) (x y : R.Cox) (hx : R.wall x h.lab = h)
    (hy : R.wall y h.lab = h) {k : R.Wall} (hk : k ∈ R.cuts x y) :
    k = h ∨ R.adj h.lab k.lab := by
  have hs := (R.wall_eq _ _ _).mp (hx.trans hy.symm)
  rcases cuts_par hk hs with hkh|ha
  · left
    obtain ⟨l,hl,he⟩ := R.mem_par.mp hs
    have e : x * R.read l = y := by rw [he,mul_inv_cancel_left]
    obtain ⟨p,i,q,rfl,hk'⟩ := mem_trace.mp (to_trace (e.symm ▸ hk))
    have hi : i = h.lab := (congrArg Wall.lab hk').symm.trans hkh
    have hp : R.read p ∈ R.par (R.star h.lab) :=
      ⟨p,fun _ ha => hl _ (List.mem_append_left _ ha),rfl⟩
    exact hk'.trans (by rw [hi,R.same_wall x _ hp,hx])
  exact Or.inr ha

theorem cuts_incident (x : R.Cox) (a : S) : R.wall x a ∈ R.cuts x (x * R.gen a) := by
  rw [R.cuts_step]
  exact Set.mem_singleton _

theorem step_bet (he : R.wall x a ∈ R.cuts x y) : R.Bet x (x*R.gen a) y := by
  intro h e
  have hn : R.wall x a ≠ h := fun hh => (show h ∈ R.cuts x y from hh ▸ he) e
  exact (R.side_away _ _ hn).symm

theorem step_down (he : R.wall x a ∈ R.cuts x y) :
    R.gap x y = R.gap (x*R.gen a) y + 1 := by
  rw [(step_bet he).add,R.gap_gen,Nat.add_comm]

theorem step_up (he : R.wall x a ∉ R.cuts x y) :
    R.gap (x*R.gen a) y = R.gap x y + 1 := by
  have hh : R.wall (x*R.gen a) a ∈ R.cuts (x*R.gen a) y := by
    rw [R.wall_back,R.mem_cuts,R.side_across,← (R.not_cuts _ _ _).mp he]
    simp
  rw [step_down hh,mul_assoc,R.gen_mul,mul_one]

end Parafree.Special.Graph

end

/-!
## The four quadrants criterion for crossing walls
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

theorem encounter (hh : h ∈ R.cuts x y) :
    ∃ p, R.Bet x p y ∧ R.wall p h.lab = h ∧ R.Bet p (p*R.gen h.lab) y := by
  obtain ⟨l,rfl,hg⟩ := geodesic x y
  obtain ⟨u,i,v,rfl,rfl⟩ := mem_trace.mp (hg.cuts.mp hh)
  refine ⟨_,hg.bet,rfl,step_bet ?_⟩
  rw [R.read_append,← mul_assoc]
  exact hg.last.cuts.mpr List.mem_cons_self

theorem crossing {t : R.Cox}
    (h₁ : h ∈ R.cuts x y) (h₂ : h ∈ R.cuts z t)
    (k₁ : R.side x k = R.side y k) (k₂ : R.side z k = R.side t k)
    (hk : k ∈ R.cuts x z) : R.adj h.lab k.lab := by
  obtain ⟨p,hp,he,_⟩ := encounter h₁
  obtain ⟨q,hq,hf,_⟩ := encounter h₂
  have hn : k ∈ R.cuts p q := by
    rw [R.mem_cuts,← hp k k₁,← hq k k₂]
    exact hk
  exact (carrier h p q he hf hn).resolve_left (fun e => h₁ (e ▸ k₁))

theorem nested {t : R.Cox} (ha : ¬R.adj h.lab k.lab)
    (h₁ : h ∈ R.cuts x y)
    (k₁ : R.side x k = R.side y k) (k₂ : k ∈ R.cuts y z)
    (ht : R.side t k = R.side z k) : R.side t h = R.side z h := by
  by_contra hn
  apply ha
  have hk : k ∈ R.cuts x z := fun e => k₂ (k₁.symm.trans e)
  exact crossing h₁ (Ne.symm hn : h ∈ R.cuts z t) k₁ ht.symm hk

theorem common_step (h₁ : h ∈ R.cuts x y) (h₂ : h ∈ R.cuts x z) :
    ∃ i, R.wall x i ∈ R.cuts x y ∧ R.wall x i ∈ R.cuts x z := by
  generalize he : R.gap x y = n
  induction n using Nat.strong_induction_on generalizing x y h with
  | h n ih =>
    obtain ⟨u,hu,hw,hv⟩ := encounter h₁
    by_cases hn : ∃ k ∈ R.cuts x u, k ∈ R.cuts x z
    · obtain ⟨k,hk,hz⟩ := hn
      have hpos : 0 < R.gap u y := by
        have hne : u ≠ y := by
          intro e
          have ha := hv.add
          rw [R.gap_gen,e,R.gap_self] at ha
          omega
        exact Nat.pos_of_ne_zero (fun e => hne (gap_zero e))
      have ht := hu.add
      obtain ⟨i,hi,hj⟩ := ih (R.gap x u) (by omega) hk hz rfl
      exact ⟨i,hu.left hi,hj⟩
    have hc : x⁻¹*u ∈ R.par (R.star h.lab) := by
      apply par_of_cuts
      intro k hk
      have heq : R.side x k = R.side z k := (R.not_cuts _ _ _).mp
        (fun h => hn ⟨k,hk,h⟩)
      have h' : h ∈ R.cuts u y := by
        have hl := hv.left (cuts_incident u h.lab)
        rwa [hw] at hl
      have hy : R.side u k = R.side y k :=
        (R.not_cuts _ _ _).mp (fun h => Set.disjoint_left.mp hu.disjoint hk h)
      exact Or.inr (crossing h₂ h' heq hy hk)
    have hw' := ((R.wall_eq _ _ _).mpr hc).trans hw
    exact ⟨h.lab,by rw [hw']; exact h₁,by rw [hw']; exact h₂⟩

end Parafree.Special.Graph

end

/-!
## Convex sets and intervals
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

def Solid (A : Set R.Cox) : Prop :=
  ∀ ⦃x y z⦄, x ∈ A → z ∈ A → R.Bet x y z → y ∈ A

def interval (x y : R.Cox) : Set R.Cox := {z | R.Bet x z y}
def residue (x : R.Cox) (D : Set S) : Set R.Cox :=
  {z | x⁻¹*z ∈ R.par D}

def hull (A : Set R.Cox) : Set R.Cox :=
  {x | ∀ B, R.Solid B → A ⊆ B → x ∈ B}

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

variable {A B : Set R.Cox} {r : R.Cox} {n j : ℕ}

theorem bet_start (x y : R.Cox) : R.Bet x x y := fun _ _ => rfl
theorem bet_end (x y : R.Cox) : R.Bet x y y := fun _ e => e

theorem bet_left_iff : R.Bet x y z ↔ R.cuts x y ⊆ R.cuts x z := by
  refine ⟨Bet.left,?_⟩
  intro h i e
  exact of_not_not fun hn => h hn e

theorem bet_disjoint : R.Bet x y z ↔ Disjoint (R.cuts y x) (R.cuts y z) := by
  rw [R.cuts_symm y x]
  refine ⟨Bet.disjoint,?_⟩
  intro h i e
  by_contra hn
  exact Set.disjoint_left.mp h hn (fun he => hn (e.trans he.symm))

theorem solid_interval (x z : R.Cox) : R.Solid (R.interval x z) := by
  intro y w p hy hp hw
  change R.Bet x y z at hy
  change R.Bet x p z at hp
  intro i e
  exact (hy i e).trans (hw i ((hy i e).symm.trans (hp i e)))

theorem mem_residue : y ∈ R.residue x D ↔ x⁻¹*y ∈ R.par D := Iff.rfl

theorem residue_self (x : R.Cox) (D : Set S) : x ∈ R.residue x D := by
  rw [mem_residue,inv_mul_cancel]
  exact Subgroup.one_mem _

theorem residue_pair (hy : y ∈ R.residue x D) (hz : z ∈ R.residue x D) : y⁻¹*z ∈ R.par D := by
  have hh := (R.par D).mul_mem ((R.par D).inv_mem (mem_residue.mp hy)) (mem_residue.mp hz)
  simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using hh

theorem solid_residue (x : R.Cox) (D : Set S) : R.Solid (R.residue x D) := by
  intro y w z hy hz h
  have hh : y⁻¹*w ∈ R.par D :=
    par_of_cuts fun _ he => cuts_par (h.left he) (residue_pair hy hz)
  rw [mem_residue]
  simpa only [mul_assoc,mul_inv_cancel_left] using (R.par D).mul_mem (mem_residue.mp hy) hh

theorem subset_hull (A : Set R.Cox) : A ⊆ R.hull A := fun _ hx _ _ h => h hx

theorem solid_hull (A : Set R.Cox) : R.Solid (R.hull A) :=
  fun _ _ _ hx hz he B hb h => hb (hx B hb h) (hz B hb h) he

theorem hull_shift (h : x ∈ R.hull A) (t : R.Cox) (ht : ∀ a ∈ A, t*a ∈ A) :
    t*x ∈ R.hull A := by
  intro B hB hb
  exact h {y | t*y ∈ B} (fun _ _ _ hy hz he => hB hy hz (he.translate t))
    (fun _ ha => hb (ht _ ha))

theorem hull_detect (hx : x ∈ R.hull A) (hh : h ∈ R.cuts p x) :
    ∃ a ∈ A, h ∈ R.cuts p a := by
  by_contra hn
  have ha : A ⊆ {y | R.side p h = R.side y h} :=
    fun w hw => of_not_not fun he => hn ⟨w,hw,he⟩
  exact hh (hx _ (fun u v w hu hw h' => Eq.trans hu (h' h ((Eq.symm hu).trans hw))) ha)

end Parafree.Special.Graph

end
