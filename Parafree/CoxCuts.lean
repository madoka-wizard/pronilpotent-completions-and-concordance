module

public import Parafree.Special
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Data.List.Induction
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Data.Set.Card
import Lean.Elab.Tactic.Omega

/-!
# The right-angled Coxeter group of a graph
-/

@[expose] public section

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

def rules : Set (FreeGroup S) :=
  {w | (∃ i : S, w = FreeGroup.of i * FreeGroup.of i) ∨
    ∃ i j : S, R.adj i j ∧
      w = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹}

abbrev Cox := PresentedGroup R.rules
def gen (i : S) : R.Cox := PresentedGroup.of i

@[simp] theorem gen_mul (i : S) : R.gen i * R.gen i = 1 := by
  have he := PresentedGroup.one_of_mem
    (show FreeGroup.of i * FreeGroup.of i ∈ R.rules from Or.inl ⟨_,rfl⟩)
  rw [map_mul] at he
  exact he

@[simp] theorem inv_gen (i : S) : (R.gen i)⁻¹ = R.gen i :=
  (eq_inv_of_mul_eq_one_left (R.gen_mul i)).symm

theorem swap {i j : S} (h : R.adj i j) : R.gen i * R.gen j = R.gen j * R.gen i := by
  have he := PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (show FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹ ∈ R.rules
    from Or.inr ⟨i,j,h,rfl⟩)
  rw [map_mul,map_mul] at he
  exact he

def read (l : List S) : R.Cox := (l.map R.gen).prod

@[simp] theorem read_nil : R.read [] = 1 := rfl
@[simp] theorem read_cons (a : S) (l : List S) :
    R.read (a::l) = R.gen a * R.read l := by simp [read]
@[simp] theorem read_single (a : S) : R.read [a] = R.gen a := by simp
@[simp] theorem read_append (l m : List S) :
    R.read (l++m) = R.read l * R.read m := by simp [read]

theorem read_reverse (l : List S) : R.read l.reverse = (R.read l)⁻¹ := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem words (x : R.Cox) : ∃ l, R.read l = x := by
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective R.rules x
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨[],(map_one _).symm⟩
  | of a => exact ⟨[a],R.read_single a⟩
  | inv_of a _ =>
    rw [map_inv]
    exact ⟨[a],(R.read_single _).trans (R.inv_gen _).symm⟩
  | mul x y hx hy =>
    obtain ⟨l,hl⟩ := hx
    obtain ⟨m,hm⟩ := hy
    exact ⟨l++m,by rw [R.read_append,hl,hm,map_mul]⟩

theorem right_induction {P : R.Cox → Prop} (x : R.Cox) (h : P 1)
    (hs : ∀ y : R.Cox, P y → ∀ i, P (y * R.gen i)) : P x := by
  obtain ⟨l,rfl⟩ := R.words x
  induction l using List.reverseRecOn with
  | nil => exact h
  | append_singleton l i ih => rw [R.read_append,R.read_single]; exact hs _ ih _

variable {G : Type v} [Group G] (f : S → G)
  (hi : ∀ i, f i * f i = 1) (hc : ∀ i j, R.adj i j → f i * f j = f j * f i)

def lift : R.Cox →* G :=
  PresentedGroup.toGroup (f := f) fun w hw => by
    rcases hw with ⟨i,rfl⟩ | ⟨i,j,h,rfl⟩
    · rw [map_mul,FreeGroup.lift_apply_of,hi]
    rw [map_mul,map_inv,map_mul,map_mul,FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of,hc _ _ h,mul_inv_cancel]

@[simp] theorem lift_gen (a : S) : R.lift f hi hc (R.gen a) = f a := PresentedGroup.toGroup.of _

theorem ext {p q : R.Cox →* G} (h : ∀ a, p (R.gen a) = q (R.gen a)) : p = q :=
  PresentedGroup.ext h

end Parafree.Special.Graph

end

/-!
## Standard parabolic subgroups and erasing retractions
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

def par (D : Set S) : Subgroup R.Cox where
  carrier := {x | ∃ l : List S, (∀ a ∈ l, a ∈ D) ∧ R.read l = x}
  one_mem' := ⟨[],by simp,rfl⟩
  mul_mem' := by
    rintro x y ⟨l,h,rfl⟩ ⟨m,k,rfl⟩
    refine ⟨l++m,?_,R.read_append _ _⟩
    intro a ha
    exact (List.mem_append.mp ha).elim (h _) (k _)
  inv_mem' := by
    rintro x ⟨l,h,rfl⟩
    exact ⟨l.reverse,fun a ha => h _ (List.mem_reverse.mp ha),R.read_reverse _⟩

def link (i : S) : Set S := {j | R.adj i j}
def star (i : S) : Set S := insert i (R.link i)

theorem generator {D : Set S} {a : S} (ha : a ∈ D) : R.gen a ∈ R.par D :=
  ⟨[a],List.forall_mem_singleton.mpr ha,R.read_single _⟩

theorem mem_par {D : Set S} {x : R.Cox} :
    x ∈ R.par D ↔ ∃ l, (∀ a ∈ l, a ∈ D) ∧ R.read l = x := Iff.rfl

theorem par_induction {D : Set S} {P : R.Cox → Prop} {x : R.Cox} (hx : x ∈ R.par D)
    (h : P 1) (hs : ∀ y, P y → ∀ i ∈ D, P (y * R.gen i)) : P x := by
  obtain ⟨l,hl,rfl⟩ := R.mem_par.mp hx
  clear hx
  induction l using List.reverseRecOn with
  | nil => exact h
  | append_singleton l i ih =>
    rw [R.read_append,R.read_single]
    exact hs _ (ih fun a ha => hl a (List.mem_append_left _ ha)) i
      (hl _ (List.mem_append_right _ List.mem_cons_self))

theorem par_mono {D E : Set S} (h : D ⊆ E) : R.par D ≤ R.par E := by
  rintro x ⟨l,hl,rfl⟩
  exact ⟨l,fun _ ha => h (hl _ ha),rfl⟩

theorem star_comm (a : S) {x : R.Cox} (hx : x ∈ R.par (R.star a)) :
    R.gen a * x = x * R.gen a := by
  apply R.par_induction (P := fun y => R.gen a * y = y * R.gen a) hx
  · rw [one_mul,mul_one]
  · intro y hy b hb
    have he : R.gen a * R.gen b = R.gen b * R.gen a := by
      rcases hb with rfl|hb
      · rfl
      exact R.swap hb
    rw [← mul_assoc,hy,mul_assoc,he,mul_assoc]

def keep (D : Set S) : R.Cox →* R.Cox :=
  R.lift (fun i => if i ∈ D then R.gen i else 1)
    (by intro i; split <;> simp)
    (by intro i j h; split <;> split <;> simp [R.swap h])

theorem keep_in (D : Set S) (x : R.Cox) : R.keep D x ∈ R.par D := by
  induction x using R.right_induction with
  | h => rw [map_one]; exact Subgroup.one_mem _
  | hs y hy i =>
    rw [map_mul,keep,lift_gen]
    apply Subgroup.mul_mem _ hy
    split
    · exact R.generator ‹_›
    exact Subgroup.one_mem _

theorem keep_fix {D : Set S} {x : R.Cox} (hx : x ∈ R.par D) : R.keep D x = x := by
  apply R.par_induction (P := fun y => R.keep D y = y) hx (map_one _)
  intro y hy i hi
  rw [map_mul,hy,keep,lift_gen,if_pos hi]

end Parafree.Special.Graph

end

/-!
## Walls as cosets of star subgroups
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

structure Wall where
  lab : S
  pos : R.Cox ⧸ R.par (R.star lab)

def wall (x : R.Cox) (a : S) : R.Wall := ⟨a,QuotientGroup.mk x⟩

@[simp] theorem lab_wall (x : R.Cox) (a : S) : (R.wall x a).lab = a := rfl

theorem wall_repr (h : R.Wall) : ∃ x, R.wall x h.lab = h := by
  rcases h with ⟨i,p⟩
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective p
  exact ⟨x,rfl⟩

theorem wall_eq (x y : R.Cox) (a : S) :
    R.wall x a = R.wall y a ↔ x⁻¹*y ∈ R.par (R.star a) := by
  rw [← QuotientGroup.eq]
  constructor
  · intro h
    exact eq_of_heq (Wall.mk.inj h).2
  exact fun h => congrArg (Wall.mk a) h

theorem same_wall (x : R.Cox) (a : S) {g : R.Cox} (hg : g ∈ R.par (R.star a)) :
    R.wall (x*g) a = R.wall x a := by
  symm
  rw [R.wall_eq,inv_mul_cancel_left]
  exact hg

@[simp] theorem wall_back (x : R.Cox) (a : S) : R.wall (x * R.gen a) a = R.wall x a :=
  R.same_wall _ _ (R.generator (Set.mem_insert _ _))

theorem wall_swap (x : R.Cox) {a b : S} (hab : R.adj a b) :
    R.wall (x * R.gen a) b = R.wall x b :=
  R.same_wall _ _ (R.generator (Or.inr (R.sym hab)))

theorem wall_cancel {x y : R.Cox} {a b : S} (he : R.wall x a = R.wall y b) :
    R.gen a * (x⁻¹*y) = (x⁻¹*y) * R.gen b := by
  have he' : a = b := congrArg Wall.lab he
  subst b
  exact R.star_comm _ ((R.wall_eq _ _ _).mp he)

theorem wall_shift (x y t : R.Cox) (a b : S) :
    R.wall (t*x) a = R.wall (t*y) b ↔ R.wall x a = R.wall y b := by
  by_cases h : a = b
  · subst b
    rw [R.wall_eq,R.wall_eq,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  exact ⟨fun e => False.elim (h (congrArg Wall.lab e)),
    fun e => False.elim (h (congrArg Wall.lab e))⟩

end Parafree.Special.Graph

end

/-!
## Counting crossings by a two-sheeted permutation action
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

def turn (h : R.Wall) (a : S) (p : R.Cox × Bool) : R.Cox × Bool :=
  (p.1 * R.gen a, if R.wall p.1 a = h then !p.2 else p.2)

theorem turn_twice (h : R.Wall) (a : S) : Function.Involutive (R.turn h a) := by
  rintro ⟨x,b⟩
  simp only [turn,mul_assoc,R.gen_mul,mul_one,R.wall_back]
  split <;> simp

theorem turn_swap (h : R.Wall) (a b : S) (he : R.adj a b) (p : R.Cox × Bool) :
    R.turn h a (R.turn h b p) = R.turn h b (R.turn h a p) := by
  rcases p with ⟨x,t⟩
  simp only [turn,mul_assoc,R.swap he,R.wall_swap x he,R.wall_swap x (R.sym he)]
  split_ifs <;> rfl

def countStep (h : R.Wall) (a : S) : Equiv.Perm (R.Cox × Bool) :=
  ⟨R.turn h a,R.turn h a,R.turn_twice h a,R.turn_twice h a⟩

def count (h : R.Wall) : R.Cox →* Equiv.Perm (R.Cox × Bool) :=
  R.lift (R.countStep h)
    (fun a => Equiv.ext (R.turn_twice h a))
    (fun a b e => Equiv.ext (R.turn_swap h a b e))

def side (x : R.Cox) (h : R.Wall) : Bool :=
  (R.count h x⁻¹ (1,false)).2

@[simp] theorem side_one (h : R.Wall) : R.side 1 h = false := by simp [side]

theorem count_fst (h : R.Wall) (x : R.Cox) : (R.count h x⁻¹ (1,false)).1 = x := by
  induction x using R.right_induction with
  | h => simp
  | hs y hy i =>
    rw [mul_inv_rev,R.inv_gen,map_mul,count,lift_gen,Equiv.Perm.mul_apply]
    change (R.count h y⁻¹ (1,false)).1 * R.gen i = _
    rw [hy]

theorem side_step (x : R.Cox) (a : S) (h : R.Wall) :
    R.side (x * R.gen a) h =
      if R.wall x a = h then !(R.side x h) else R.side x h := by
  rw [side,mul_inv_rev,R.inv_gen,map_mul,count,lift_gen,Equiv.Perm.mul_apply]
  change (R.turn h a (R.count h x⁻¹ (1,false))).2 = _
  rw [turn]
  dsimp only
  rw [R.count_fst]
  rfl

@[simp] theorem side_across (x : R.Cox) (a : S) :
    R.side (x*R.gen a) (R.wall x a) = !(R.side x (R.wall x a)) := by
  rw [R.side_step,if_pos rfl]

theorem side_away (x : R.Cox) (a : S) {h : R.Wall} (hne : R.wall x a ≠ h) :
    R.side (x*R.gen a) h = R.side x h := by rw [R.side_step,if_neg hne]

end Parafree.Special.Graph

end

/-!
## Separating walls and wall lists along words
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

def cuts (x y : R.Cox) : Set R.Wall := {h | R.side x h ≠ R.side y h}

def trace (x : R.Cox) : List S → List R.Wall
  | [] => []
  | a::l => R.wall x a :: trace (x * R.gen a) l

theorem mem_cuts (x y : R.Cox) (h : R.Wall) :
    h ∈ R.cuts x y ↔ R.side x h ≠ R.side y h := Iff.rfl

theorem not_cuts (x y : R.Cox) (h : R.Wall) :
    h ∉ R.cuts x y ↔ R.side x h = R.side y h := not_not

@[simp] theorem cuts_self (x : R.Cox) : R.cuts x x = ∅ := by ext; simp [cuts]

theorem cuts_symm (x y : R.Cox) : R.cuts x y = R.cuts y x := by ext; exact ne_comm

theorem cuts_triangle (x y z : R.Cox) : R.cuts x z ⊆ R.cuts x y ∪ R.cuts y z :=
  fun _ h => or_iff_not_imp_left.mpr fun h₁ h₂ => h (((not_not.mp h₁)).trans h₂)

theorem cuts_step (x : R.Cox) (a : S) : R.cuts x (x * R.gen a) = {R.wall x a} := by
  ext h
  rw [mem_cuts,R.side_step,Set.mem_singleton_iff]
  split
  · subst h; simp
  rename_i hne
  simp [Ne.symm hne]

@[simp] theorem trace_nil (x : R.Cox) : R.trace x [] = [] := rfl
@[simp] theorem trace_cons (x : R.Cox) (a : S) (l : List S) :
    R.trace x (a::l) = R.wall x a :: R.trace (x*R.gen a) l := rfl

theorem trace_append (x : R.Cox) (l m : List S) :
    R.trace x (l++m) = R.trace x l ++ R.trace (x * R.read l) m := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp only [List.cons_append,trace_cons,ih,read_cons,mul_assoc]

@[simp] theorem trace_length (x : R.Cox) (l : List S) : (R.trace x l).length = l.length := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp [ih]

@[simp] theorem trace_lab (x : R.Cox) (l : List S) :
    (R.trace x l).map Wall.lab = l := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp [ih]

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

theorem mem_trace :
    h ∈ R.trace x l ↔ ∃ p a q, l = p ++ a::q ∧ h = R.wall (x*R.read p) a := by
  constructor
  · induction l generalizing x with
    | nil => simp
    | cons i l ih =>
      rw [trace_cons,List.mem_cons]
      rintro (rfl|hs)
      · exact ⟨[],i,l,rfl,by simp⟩
      obtain ⟨p,a,q,rfl,he⟩ := ih hs
      exact ⟨i::p,a,q,rfl,by rw [he,R.read_cons,mul_assoc]⟩
  rintro ⟨p,a,q,rfl,rfl⟩
  rw [trace_append]
  exact List.mem_append_right _ List.mem_cons_self

theorem to_trace (hh : h ∈ R.cuts x (x * R.read l)) : h ∈ R.trace x l := by
  induction l generalizing x with
  | nil => simp at hh
  | cons a l ih =>
    rw [R.read_cons,← mul_assoc] at hh
    rcases R.cuts_triangle x (x*R.gen a) _ hh with h|h
    · rw [R.cuts_step] at h
      exact List.mem_cons.mpr (Or.inl h)
    exact List.mem_cons.mpr (Or.inr (ih h))

theorem lab_mem (hh : h ∈ R.cuts x (x * R.read l)) : h.lab ∈ l := by
  simpa only [R.trace_lab] using List.mem_map_of_mem (f := Wall.lab) (to_trace hh)

theorem cuts_finite (x y : R.Cox) : (R.cuts x y).Finite := by
  obtain ⟨l,hl⟩ := R.words (x⁻¹*y)
  have he : x * R.read l = y := by rw [hl,mul_inv_cancel_left]
  exact (R.trace x l).finite_toSet.subset (fun _ h => to_trace (he.symm ▸ h))

end Parafree.Special.Graph

end

/-!
## Deleting the two letters at a repeated wall
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

def Geo (x : R.Cox) (l : List S) : Prop := (R.trace x l).Nodup

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

theorem Geo.cons : R.Geo x (a::l) ↔
    R.wall x a ∉ R.trace (x*R.gen a) l ∧ R.Geo (x*R.gen a) l :=
  List.nodup_cons

theorem Geo.nil (x : R.Cox) : R.Geo x [] := List.nodup_nil

theorem Geo.cuts (g : R.Geo x l) : h ∈ R.cuts x (x * R.read l) ↔ h ∈ R.trace x l := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hn,gl⟩ := Geo.cons.mp g
    rw [R.read_cons,← mul_assoc,R.trace_cons,List.mem_cons,← ih gl]
    by_cases he : R.wall x a = h
    · subst h
      have hh := (R.not_cuts _ _ _).mp (mt (ih gl).mp hn)
      rw [R.mem_cuts,← hh,R.side_across]
      simp
    rw [R.mem_cuts,R.mem_cuts,R.side_away _ _ he]
    simp [Ne.symm he]

theorem Geo.range (g : R.Geo x l) :
    R.cuts x (x * R.read l) = {h | h ∈ R.trace x l} :=
  Set.ext (fun _ => g.cuts)

theorem erase_first (hh : R.wall x a ∈ R.trace (x*R.gen a) l) :
    ∃ m, R.read m = R.read (a::l) ∧ m.length < (a::l).length := by
  obtain ⟨p,b,q,rfl,he⟩ := mem_trace.mp hh
  have hab : a = b := congrArg Wall.lab he
  subst b
  have he' : R.wall x a = R.wall (x*R.read p) a := by
    have hh := (R.wall_eq _ _ _).mp he
    rw [mul_assoc,inv_mul_cancel_left] at hh
    apply (R.wall_eq _ _ _).mpr
    rw [inv_mul_cancel_left]
    have hm := (R.par (R.star a)).mul_mem
      (R.generator (D := R.star a) (Set.mem_insert _ _)) hh
    rwa [← mul_assoc,R.gen_mul,one_mul] at hm
  have hc := R.wall_cancel he'
  rw [inv_mul_cancel_left] at hc
  refine ⟨p++q,?_,?_⟩
  · rw [R.read_append,R.read_cons,R.read_append,R.read_cons,← mul_assoc,hc]
    rw [mul_assoc,← mul_assoc (R.gen a) (R.gen a),R.gen_mul,one_mul]
  simp only [List.length_cons,List.length_append]
  omega

theorem erase_pair (hg : ¬R.Geo x l) :
    ∃ m, R.read m = R.read l ∧ m.length < l.length := by
  induction l generalizing x with
  | nil => exact False.elim (hg (Geo.nil _))
  | cons a l ih =>
    by_cases he : R.wall x a ∈ R.trace (x*R.gen a) l
    · exact erase_first he
    obtain ⟨m,hm,hl⟩ := ih (x := x * R.gen a) (fun h => hg (Geo.cons.mpr ⟨he,h⟩))
    exact ⟨a::m,by rw [R.read_cons,R.read_cons,hm],Nat.succ_lt_succ hl⟩

theorem geodesic (x y : R.Cox) : ∃ l, x * R.read l = y ∧ R.Geo x l := by
  obtain ⟨l,hl⟩ := R.words (x⁻¹*y)
  have he : ∃ n, ∃ l, x * R.read l = y ∧ l.length = n :=
    ⟨_,l,by rw [hl,mul_inv_cancel_left],rfl⟩
  obtain ⟨m,hm,hk⟩ := Nat.find_spec he
  refine ⟨m,hm,?_⟩
  by_contra hn
  obtain ⟨p,hp,ht⟩ := erase_pair hn
  have hg := Nat.find_min' he (m := p.length) ⟨p,by rw [hp,hm],rfl⟩
  omega

end Parafree.Special.Graph

end
