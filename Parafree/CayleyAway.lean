module

public import Parafree.Filling
import Lean.Elab.Tactic.Omega

/-!
# The vertices of a Cayley graph and the trace of a word
-/

@[expose] public section

noncomputable section

namespace Parafree.Dehn

open scoped Classical

universe u v

/-- The generating map is extended multiplicatively, with no restriction on the relations. -/
structure Cayley (G : Type u) [Group G] (α : Type v) where
  eval : FreeGroup α →* G
  onto : Function.Surjective eval

def Presentation.cayley {G : Type u} [Group G] {α : Type v}
    (P : Presentation G α) : Cayley G α := ⟨P.eval,P.onto⟩

namespace Cayley

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

def edge (x y : G) : Prop := ∃ e, x * C.eval (letter e) = y

/-- S is precisely the set of vertices visited, allowing multiple visits. -/
inductive Path : G → G → Set G → ℕ → Prop
  | nil (x : G) : Path x x {x} 0
  | cons {x y z : G} {S : Set G} {n : ℕ} :
      C.edge x y → Path y z S n → Path x z (insert x S) (n+1)

theorem spelled (x : G) (hw : Spells w n) : ∃ S, C.Path x (x*C.eval w) S n := by
  induction hw generalizing x with
  | nil =>
    rw [map_one,mul_one]
    exact ⟨_,.nil x⟩
  | cons e _ ih =>
    rw [map_mul,← mul_assoc]
    obtain ⟨S,hS⟩ := ih (x*C.eval (letter e))
    exact ⟨_,.cons ⟨e,rfl⟩ hS⟩

theorem connected (x y : G) : ∃ n, ∃ S, C.Path x y S n := by
  obtain ⟨w,hw⟩ := C.onto (x⁻¹*y)
  obtain ⟨n,hn⟩ := exists_spelling w
  refine ⟨n,?_⟩
  have he := C.spelled x hn
  rwa [hw,mul_inv_cancel_left] at he

variable {C}

theorem edge.sym (h : C.edge x y) : C.edge y x := by
  obtain ⟨⟨a,t⟩,rfl⟩ := h
  refine ⟨(a,!t),?_⟩
  cases t <;> simp [letter]

theorem Path.src (h : C.Path x y S n) : x ∈ S := by
  cases h <;> simp

theorem Path.dst (h : C.Path x y S n) : y ∈ S := by
  induction h with
  | nil => simp
  | cons _ _ ih => exact Or.inr ih

theorem Path.append (h : C.Path x y S n) (k : C.Path y z T m) : C.Path x z (S ∪ T) (n+m) := by
  induction h with
  | nil =>
    have hh : {_} ∪ T = T := Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr k.src)
    rwa [hh,Nat.zero_add]
  | cons he _ ih =>
    rw [Set.insert_union,Nat.succ_add]
    exact .cons he (ih k)

theorem Path.reverse (h : C.Path x y S n) : C.Path y x S n := by
  induction h with
  | nil => exact .nil _
  | @cons a b c S n he h ih =>
    have hh := ih.append (Path.cons he.sym (.nil a))
    have hu : S ∪ insert b {a} = insert a S := by
      ext z
      have := h.src
      simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
      rcases eq_or_ne z b with rfl|hn
      · simp [this]
      simp [hn,or_comm]
    rwa [hu] at hh

end Cayley

end Parafree.Dehn

end

/-!
## Vertex distance and shortest paths
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

def dist (x y : G) := Nat.find (C.connected x y)

abbrev Side (x y : G) (S : Set G) := C.Path x y S (C.dist x y)

theorem shortest (x y : G) : ∃ S, C.Side x y S := Nat.find_spec (C.connected x y)

theorem Path.le {C : Cayley G α} (h : C.Path x y S n) : C.dist x y ≤ n :=
  Nat.find_min' (C.connected x y) ⟨S,h⟩

@[simp] theorem dist_self (x : G) : C.dist x x = 0 :=
  Nat.eq_zero_of_le_zero ((Path.nil (C := C) x).le)

theorem dist_zero (h : C.dist x y = 0) : x = y := by
  obtain ⟨S,hS⟩ := C.shortest x y
  unfold Side at hS
  rw [h] at hS
  cases hS
  rfl

theorem rev_le (x y : G) : C.dist x y ≤ C.dist y x :=
  (C.shortest y x).choose_spec.reverse.le

theorem symm (x y : G) : C.dist x y = C.dist y x :=
  le_antisymm (C.rev_le x y) (C.rev_le y x)

theorem tri (x y z : G) : C.dist x z ≤ C.dist x y + C.dist y z :=
  ((C.shortest x y).choose_spec.append (C.shortest y z).choose_spec).le

theorem hop (he : C.edge x y) : C.dist x y ≤ 1 :=
  (Path.cons he (.nil _)).le

theorem hop_rev (he : C.edge x y) : C.dist y x ≤ 1 := C.hop he.sym

theorem Side.sym {C : Cayley G α} (h : C.Side x y S) : C.Side y x S := by
  unfold Side
  rw [C.symm]
  exact h.reverse

theorem Path.toSide {C : Cayley G α} (h : C.Path x y S n) (he : n ≤ C.dist x y) :
    C.Side x y S := by
  unfold Side
  rw [le_antisymm h.le he]
  exact h

end Parafree.Dehn.Cayley

end

/-!
## Cutting a geodesic at a vertex
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

variable {C}

theorem Path.cut (h : C.Path x y S n) (hz : z ∈ S) :
    ∃ U V i j, C.Path x z U i ∧ C.Path z y V j ∧ i+j=n ∧ U ∪ V = S := by
  induction h with
  | nil a =>
    obtain rfl : z = a := hz
    exact ⟨_,_,_,_,.nil _,.nil _,rfl,Set.union_self _⟩
  | @cons a b c S n he h ih =>
    rcases hz with hh|hz
    · change z = a at hh
      subst z
      refine ⟨_,_,_,_,.nil _,.cons he h,by simp,?_⟩
      exact Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    obtain ⟨U,V,i,j,h₁,h₂,hn,hs⟩ := ih hz
    exact ⟨_,_,_,_,.cons he h₁,h₂,by omega,by rw [Set.insert_union,hs]⟩

theorem Path.through (h : C.Path x y S n) (hz : z ∈ S) :
    C.dist x z + C.dist z y ≤ n := by
  obtain ⟨U,V,i,j,h₁,h₂,hn,_⟩ := h.cut hz
  exact hn ▸ Nat.add_le_add h₁.le h₂.le

theorem Side.via (h : C.Side x y S) (hz : z ∈ S) :
    C.dist x z + C.dist z y = C.dist x y :=
  le_antisymm (h.through hz) (C.tri _ _ _)

theorem Side.pieces (h : C.Side x y S) (hz : z ∈ S) :
    ∃ U V, C.Side x z U ∧ C.Side z y V ∧ U ∪ V = S := by
  obtain ⟨U,V,i,j,h₁,h₂,hn,hs⟩ := h.cut hz
  have hh := h.via hz
  have := h₁.le
  have := h₂.le
  exact ⟨U,V,h₁.toSide (by omega),h₂.toSide (by omega),hs⟩

end Parafree.Dehn.Cayley

end

/-!
## Subpaths in an arbitrary chosen geodesic
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

variable {C}

theorem Side.segment (h : C.Side x y S) (hp : p ∈ S) (hq : q ∈ S) :
    ∃ V ⊆ S, C.Side p q V := by
  obtain ⟨U,W,h₁,h₂,hs⟩ := h.pieces hp
  subst S
  rcases hq with hq|hq
  · obtain ⟨A,B,ha,hb,hh⟩ := h₁.pieces hq
    subst U
    exact ⟨B,fun _ e => Or.inl (Or.inr e),hb.sym⟩
  obtain ⟨A,B,ha,hb,hh⟩ := h₂.pieces hq
  subst W
  exact ⟨A,fun _ e => Or.inr (Or.inl e),ha⟩

theorem Path.place (h : C.Path x y S n) (hi : i ≤ n) :
    ∃ z ∈ S, C.dist x z ≤ i ∧ i+C.dist z y ≤ n := by
  induction h generalizing i with
  | nil a => exact ⟨a,Set.mem_singleton _,by simp,by simpa using hi⟩
  | @cons a b c S n he h ih =>
    cases i with
    | zero =>
      exact ⟨a,Or.inl rfl,by simp,by simpa using (Path.cons he h).le⟩
    | succ i =>
      obtain ⟨z,hz,h₁,h₂⟩ := ih (by omega : i ≤ n)
      have := C.hop he
      have := C.tri a b z
      exact ⟨z,Or.inr hz,by omega,by omega⟩

theorem Side.point (h : C.Side x y S) (hi : i ≤ C.dist x y) :
    ∃ z ∈ S, C.dist x z = i := by
  obtain ⟨z,hz,h₁,h₂⟩ := h.place hi
  have hh := h.via hz
  exact ⟨z,hz,by omega⟩

theorem Side.from_point (h : C.Side x y S) (hp : p ∈ S)
    (hi : i ≤ C.dist p y) :
    ∃ z ∈ S, C.dist p z = i ∧ C.dist x z = C.dist x p + i := by
  obtain ⟨A,B,h₁,h₂,rfl⟩ := h.pieces hp
  obtain ⟨z,hz,he⟩ := h₂.point hi
  have h₃ := h₂.via hz
  have h₄ := h.via (show z ∈ A ∪ B from Or.inr hz)
  have := h.via hp
  exact ⟨z,Or.inr hz,he,by omega⟩

end Parafree.Dehn.Cayley

end

/-!
## Points at distance twice the radius or at a nearer endpoint
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

def Outside (p : G) (D : ℕ) (S : Set G) : Prop := ∀ z ∈ S, D ≤ C.dist p z

def Gap (D : ℕ) (S T : Set G) : Prop :=
  ∀ p ∈ S, ∃ z ∈ T, C.dist p z ≤ D

def Bypass (p : G) (D : ℕ) (x y : G) (n : ℕ) : Prop :=
  ∃ S i, C.Path x y S i ∧ i ≤ n ∧ C.Outside p D S

variable {C}

theorem Outside.mono (h : C.Outside p D S) (he : T ⊆ S) : C.Outside p D T :=
  fun _ e => h _ (he e)

theorem Outside.join (h : C.Outside p D S) (k : C.Outside p D T) :
    C.Outside p D (S ∪ T) := fun _ e => e.elim (h _) (k _)

theorem Bypass.mono (h : C.Bypass p D x y n) (he : n ≤ m) : C.Bypass p D x y m := by
  obtain ⟨S,i,hs,hi,hh⟩ := h
  exact ⟨S,i,hs,hi.trans he,hh⟩

theorem Bypass.sym (h : C.Bypass p D x y n) : C.Bypass p D y x n := by
  obtain ⟨S,i,hs,hi,hh⟩ := h
  exact ⟨S,i,hs.reverse,hi,hh⟩

theorem Bypass.append (h : C.Bypass p D x y n) (k : C.Bypass p D y z m) :
    C.Bypass p D x z (n+m) := by
  obtain ⟨S,i,hs,hi,hh⟩ := h
  obtain ⟨T,j,ht,hj,hk⟩ := k
  exact ⟨_,_,hs.append ht,Nat.add_le_add hi hj,hh.join hk⟩

theorem Side.bypass (h : C.Side a b S) (ho : C.Outside p D S) (hx : x ∈ S)
    (hy : y ∈ S) (hd : C.dist x y ≤ n) : C.Bypass p D x y n := by
  obtain ⟨W,hw,hh⟩ := h.segment hx hy
  exact ⟨_,_,hh,hd,ho.mono hw⟩

theorem bypass_short (hd : C.dist x y ≤ n) (hn : D+n ≤ C.dist p x) :
    C.Bypass p D x y n := by
  obtain ⟨S,hs⟩ := C.shortest x y
  refine ⟨S,_,hs,hd,?_⟩
  intro z hz
  have hh := hs.via hz
  have hu := C.tri p z x
  rw [C.symm z x] at hu
  omega

theorem bypass_self (hd : D ≤ C.dist p x) (n : ℕ) : C.Bypass p D x x n := by
  exact ⟨_,_,.nil _,Nat.zero_le _,fun z hz => by rwa [show z = x from hz]⟩

end Parafree.Dehn.Cayley

end

/-!
## Connecting the two ends of the central segment to the other sides
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

def Arm (p : G) (D : ℕ) (T : Set G) (x : G) : Prop :=
  D ≤ C.dist p x ∧ C.dist p x ≤ 2*D ∧
  ∃ q ∈ T, C.Bypass p D x q D ∧ C.dist p q ≤ 3*D

variable {C}

theorem Side.arm (h : C.Side a b S) (hp : p ∈ S) (hb : b ∈ T)
    (he : C.Gap D S T) (ho : C.Outside p D T) :
    ∃ r ∈ S, C.Arm p D T r ∧ C.dist a r = C.dist a p + C.dist p r := by
  by_cases hh : 2*D ≤ C.dist p b
  · obtain ⟨r,hr,hd,ha⟩ := h.from_point hp hh
    obtain ⟨q,hq,hq'⟩ := he _ hr
    have := C.tri p r q
    exact ⟨r,hr,⟨by omega,by omega,q,hq,bypass_short hq' (by omega),by omega⟩,by omega⟩
  have hd := ho _ hb
  exact ⟨b,h.dst,⟨hd,by omega,b,hb,bypass_self hd D,by omega⟩,(h.via hp).symm⟩

theorem Side.arms (h : C.Side a b S) (hp : p ∈ S) (ha : a ∈ T) (hb : b ∈ T)
    (he : C.Gap D S T) (ho : C.Outside p D T) :
    ∃ l r, C.Arm p D T l ∧ C.Arm p D T r ∧ C.dist l r = C.dist l p + C.dist p r := by
  obtain ⟨l,hl,hl',h₁⟩ := h.sym.arm hp ha he ho
  obtain ⟨r,hr,hr',h₂⟩ := h.arm hp hb he ho
  have h₃ := h.via hl
  have h₄ := h.via hp
  have h₅ := C.tri a l r
  have h₆ := C.tri l p r
  rw [C.symm b l,C.symm b p,C.symm p l] at h₁
  exact ⟨l,r,hl',hr',by omega⟩

end Parafree.Dehn.Cayley

end
