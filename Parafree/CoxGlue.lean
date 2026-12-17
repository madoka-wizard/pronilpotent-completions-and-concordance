module

public import Parafree.CoxProjection
public import Parafree.CoxSpecial
import Lean.Elab.Tactic.Omega

/-!
# Crossing an oriented wall between two quasiconvex layers
-/

@[expose] public section

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)


structure Junction (U : Set R.Cox) (n j : ℕ) (A : Set R.Cox)
    (L : R.Door) (B : Set R.Cox) : Prop where
  left : R.QC A n
  right : R.QC B n
  incl : A ⊆ U
  incl' : B ⊆ U
  src : R.Near A n L.src
  dst : R.Near B n L.dst
  to_right : ∀ p ∈ L.room, R.Near A (gateBound S n) p → R.Near B j p
  to_left : ∀ p ∈ L.room, R.Near B (gateBound S n) p → R.Near A j p

def crossBound (S : Type u) (n j : ℕ) := gateBound S n + j + n
def routeBound (S : Type u) (n j : ℕ) := crossBound S n j + crossBound S n j + n

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

variable {A B : Set R.Cox} {r : R.Cox} {n j : ℕ}

variable {w : R.Cox} {L M N : R.Door}

variable {C D₁ E₁ U : Set R.Cox} {m₁ : ℕ}


theorem Junction.rev (h : R.Junction U n j A L B) : R.Junction U n j B L.rev A where
  left := h.right
  right := h.left
  incl := h.incl'
  incl' := h.incl
  src := h.dst
  dst := by rw [Door.rev_dst];exact h.src
  to_right := by rw [Door.rev_room];exact h.to_left
  to_left := by rw [Door.rev_room];exact h.to_right

theorem Junction.cross (h : R.Junction U n j A L B) (hx : R.Facing L A n x)
    (hy : R.Facing L.rev B n y) (hw : w ∈ L.room) (he : R.Bet x w y) :
    R.Near A (crossBound S n j) w ∧ R.Near B (crossBound S n j) w := by
  obtain ⟨p,hp⟩ := L.gate x
  obtain ⟨q,hq⟩ := L.gate y
  have ha := hx.near p hp
  have hb := hy.near q (by rwa [Door.rev_room])
  have hw' := hp.interval hq hw he
  exact ⟨h.left.between ha (h.to_left _ hq.mem hb) hw',
    h.right.between hb (h.to_right _ hp.mem ha) hw'.sym⟩

theorem cross_ge (S : Type u) (n j : ℕ) : n ≤ crossBound S n j := Nat.le_add_left _ _

theorem route_ge (S : Type u) (n j : ℕ) : n ≤ routeBound S n j := Nat.le_add_left _ _

end Parafree.Special.Graph

end

/-!
## Composing separated wall crossings
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)


inductive Route (U : Set R.Cox) (n j : ℕ) :
    Set R.Cox → R.Door → R.Door → Set R.Cox → Prop
  | single {A B L} : R.Junction U n j A L B → Route U n j A L L B
  | cons {A B C L M N} : R.Junction U n j A L B → L.Separated M →
      Route U n j B M N C → Route U n j A L N C

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

variable {A B : Set R.Cox} {r : R.Cox} {n j : ℕ}

variable {w : R.Cox} {L M N : R.Door}

variable {C D₁ E₁ U : Set R.Cox} {m₁ : ℕ}


theorem Route.src (h : R.Route U n j A L M B) : R.Near A n L.src := by
  cases h with
  | single h => exact h.src
  | cons h _ _ => exact h.src

theorem Route.dst (h : R.Route U n j A L M B) : R.Near B n M.dst := by
  induction h with
  | single h => exact h.dst
  | cons _ _ _ ih => exact ih

theorem Route.first (h : R.Route U n j A L M B) : R.QC A n := by
  cases h with
  | single h => exact h.left
  | cons h _ _ => exact h.left

theorem Route.last (h : R.Route U n j A L M B) : R.QC B n := by
  induction h with
  | single h => exact h.right
  | cons _ _ _ ih => exact ih

theorem Route.pre (h : R.Route U n j A L M B) (hx : L.pre x) : M.pre x := by
  induction h with
  | single => exact hx
  | cons _ ha _ ih => exact ih (ha.toApart.ordered_rev hx)

theorem Route.post (h : R.Route U n j A L M B) (hy : M.post y) : L.post y := by
  induction h with
  | single => exact hy
  | cons _ ha _ ih => exact ha.toApart.ordered (ih hy)

theorem Route.ne (h : R.Route U n j A L M B) (hx : L.pre x) (hy : M.post y) :
    x ≠ y := by
  intro e
  exact Door.split hx (h.post hy) (congrArg (fun z => R.side z L.fence) e)

theorem Route.beginFacing (h : R.Route U n j A L M B) (hx : L.pre x)
    (ha : x ∈ A) : R.Facing L A n x :=
  Facing.start h.first h.src ((Near.self ha).mono (Nat.zero_le _)) hx

theorem Route.endFacing (h : R.Route U n j A L M B) (hy : M.post y)
    (hb : y ∈ B) : R.Facing M.rev B n y :=
  Facing.start h.last h.dst ((Near.self hb).mono (Nat.zero_le _)) ((M.rev_pre _).mpr hy)

theorem Route.firstGate [Finite S] (h : R.Route U n j A L M B)
    (hy : R.Facing M.rev B n y) :
    ∃ C, R.Junction U n j A L C ∧ R.Facing L.rev C n y := by
  cases h with
  | single h => exact ⟨_,h,hy⟩
  | @cons A B C L K M hl hs ht =>
    have hh := ht.post ((M.rev_pre _).mp hy.pre)
    refine ⟨_,hl,Facing.next hs.rev hl.right hl.dst ?_ ((K.rev_pre y).mpr hh)⟩
    rw [Door.rev_dst]
    exact ht.src

end Parafree.Special.Graph

end

/-!
## Covering each point of the interval by one layer
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

variable {A B : Set R.Cox} {r : R.Cox} {n j : ℕ}

variable {w : R.Cox} {L M N : R.Door}

variable {C D₁ E₁ U : Set R.Cox} {m₁ : ℕ}


variable [Finite S]

theorem Route.before (h : R.Route U n j A L M B) (hx : R.Facing L A n x)
    (hy : R.Facing M.rev B n y) (hw : R.Bet x w y) (hl : L.pre w)
    (hu : R.Bet x p w) (hp : R.Near A (crossBound S n j) p) :
    R.Near U (routeBound S n j) w := by
  obtain ⟨C,hj,hc⟩ := h.firstGate hy
  obtain ⟨v,hv,he⟩ := Door.encounter hl ((L.rev_pre _).mp hc.pre)
  have hg := (hj.cross hx hc hv (hw.right_trans he)).1
  exact (hj.left.between hp hg (hw.inside hu he)).subset hj.incl

theorem Route.sweep (h : R.Route U n j A L M B) (hx : R.Facing L A n x)
    (hy : R.Facing M.rev B n y) (hw : R.Bet x w y) (hb : y ∈ B)
    (hu : R.Bet x p w) (hp : R.Near A (crossBound S n j) p) :
    R.Near U (routeBound S n j) w := by
  induction h generalizing p with
  | @single A B L hj =>
    rcases L.either w with hl|hl
    · exact (Route.single hj).before hx hy hw hl hu hp
    obtain ⟨v,hv,he⟩ := Door.encounter hx.pre hl
    have hg := (hj.cross hx hy hv (hw.left_trans he)).2
    have hv' : R.Near B (crossBound S n j) y := (Near.self hb).mono (Nat.zero_le _)
    exact (hj.right.between hg hv' (hw.inside he (bet_end _ _))).subset hj.incl'
  | @cons A B C L K M hj hs ht ih =>
    rcases L.either w with hl|hl
    · exact (Route.cons hj hs ht).before hx hy hw hl hu hp
    obtain ⟨v,hv,he⟩ := Door.encounter hx.pre hl
    have hh := ht.post ((M.rev_pre _).mp hy.pre)
    have hc : R.Facing L.rev B n y :=
      Facing.next hs.rev hj.right hj.dst (by rw [Door.rev_dst];exact ht.src)
        ((K.rev_pre y).mpr hh)
    have hg := (hj.cross hx hc hv (hw.left_trans he)).2
    have hd := Facing.next hs hj.right ht.src hj.dst hx.pre
    exact ih hd hy hb he hg

theorem Route.between (h : R.Route U n j A L M B)
    (hx : L.pre x) (hy : M.post y) (ha : x ∈ A) (hb : y ∈ B) (hw : R.Bet x w y) :
    R.Near U (routeBound S n j) w :=
  h.sweep (h.beginFacing hx ha) (h.endFacing hy hb) hw hb
    (bet_start _ _) ((Near.self ha).mono (Nat.zero_le _))

end Parafree.Special.Graph

end

/-!
## Global injectivity and quasiconvexity from the layer data
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)


structure Atlas {α : Type v} (g : α → R.Cox) (n j : ℕ) : Prop where
  connect : ∀ a b, a ≠ b →
    (g a ≠ g b ∧ ∃ A ⊆ Set.range g, g a ∈ A ∧ g b ∈ A ∧ R.QC A n) ∨
    (∃ A L M B, R.Route (Set.range g) n j A L M B ∧
      L.pre (g a) ∧ M.post (g b) ∧ g a ∈ A ∧ g b ∈ B)

variable {R} {α : Type v} {g : α → R.Cox} {n j : ℕ}

theorem Atlas.inj (h : R.Atlas g n j) : Function.Injective g := by
  intro a b he
  by_contra hn
  rcases h.connect a b hn with h|⟨A,L,M,B,hr,hx,hy,_⟩
  · exact h.1 he
  exact hr.ne hx hy he

theorem Atlas.qc [Finite S] (h : R.Atlas g n j) :
    R.QC (Set.range g) (routeBound S n j) := by
  rintro _ w _ ⟨a,rfl⟩ ⟨b,rfl⟩ he
  by_cases hn : a = b
  · subst b
    rw [← cuts_ext (fun k => he k rfl)]
    exact ⟨g a,⟨a,rfl⟩,by simp⟩
  rcases h.connect a b hn with ⟨_,A,ha,hx,hy,hc⟩|⟨A,L,M,B,hr,hx,hy,hu,hv⟩
  · exact ((hc hx hy he).subset ha).mono (route_ge _ _ _)
  exact hr.between hx hy hu hv he

theorem QC.mono {A : Set R.Cox} (h : R.QC A n) (hn : n ≤ j) :
    R.QC A j := fun _ _ _ hx hy he => (h hx hy he).mono hn

end Parafree.Special.Graph

end
