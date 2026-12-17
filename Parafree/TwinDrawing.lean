module

public import Parafree.TwinReduction
public import Parafree.CoxAtlas
import Lean.Elab.Tactic.Omega

/-!
# Both orientations of the stable letter
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)


def step (s : Bool) : G := if s then T.P.t else T.P.t⁻¹

@[simp] theorem step_true : T.step true = T.P.t := rfl
@[simp] theorem step_false : T.step false = T.P.t⁻¹ := rfl

theorem step_rev (s : Bool) : T.step (!s) = (T.step s)⁻¹ := by cases s <;> simp

theorem step_rel (s : Bool) (x : T.P.A) :
    T.P.i (T.j s x) * T.step s = T.step s * T.P.i (T.j (!s) x) := by
  cases s
  · rw [Bool.not_false,T.step_false,← T.relation x]
    simp only [← mul_assoc,inv_mul_cancel,one_mul]
  rw [Bool.not_true,T.step_true,← T.relation x,inv_mul_cancel_right]

theorem slide (s : Bool) (b : T.P.B) (hb : b ∈ T.J s) :
    ∃ c : T.P.B, T.P.i b * T.step s = T.step s * T.P.i c := by
  obtain ⟨x,rfl⟩ := hb
  exact ⟨_,T.step_rel s x⟩

theorem pinch (s : Bool) (b : T.P.B) (hb : b ∈ T.J (!s)) :
    ∃ c : T.P.B, T.step s * T.P.i b * T.step (!s) = T.P.i c := by
  obtain ⟨c,hc⟩ := T.slide _ b hb
  refine ⟨c,?_⟩
  rw [mul_assoc,hc,T.step_rev,mul_inv_cancel_left]

def Clean (s : Bool) (b : T.P.B) (t : Bool) : Prop := t = !s → b ∉ T.J t

end Parafree.Coherence.Twin

end

/-!
## Reduced trips, with the first crossing fixed
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)


inductive Trip : G → Bool → G → Prop
  | last (a : G) (s : Bool) (b : T.P.B) : Trip a s (a*T.step s*T.P.i b)
  | next (a : G) (s : Bool) (b : T.P.B) (t : Bool) {h : G} :
      T.Clean s b t → Trip (a*T.step s*T.P.i b) t h → Trip a s h

def Goes (a h : G) : Prop := (∃ b, a * T.P.i b = h) ∨ ∃ b s, T.Trip (a*T.P.i b) s h

variable {T} {a h : G} {s : Bool}

theorem Trip.drop (ht : T.Trip a s h) : T.Goes (a * T.step s) h := by
  cases ht with
  | last _ _ b => exact Or.inl ⟨b,rfl⟩
  | next _ _ b t _ hu => exact Or.inr ⟨b,t,hu⟩

theorem Trip.goes (ht : T.Trip a s h) : T.Goes a h := by
  refine Or.inr ⟨1,s,?_⟩
  rw [map_one,mul_one]
  exact ht

theorem Goes.back (b : T.P.B) (ht : T.Goes (a*T.P.i b) h) : T.Goes a h := by
  rcases ht with ⟨c,rfl⟩|⟨c,t,hu⟩
  · exact Or.inl ⟨b*c,by rw [map_mul,mul_assoc]⟩
  exact Or.inr ⟨b*c,t,by rw [map_mul,← mul_assoc];exact hu⟩

theorem Goes.retreat (s : Bool) (ht : T.Goes (a*T.step s) h) : T.Goes a h := by
  rcases ht with ⟨b,rfl⟩|⟨b,t,hu⟩
  · exact (Trip.last (T := T) a s b).goes
  by_cases hc : T.Clean s b t
  · exact (Trip.next a s b t hc hu).goes
  have he : t = !s := of_not_not fun h => hc fun e => False.elim (h e)
  subst t
  have hb : b ∈ T.J (!s) := of_not_not fun h => hc fun _ => h
  obtain ⟨c,hc⟩ := T.pinch s b hb
  have hh := hu.drop
  rw [mul_assoc a,mul_assoc a,hc] at hh
  exact hh.back c

end Parafree.Coherence.Twin

end

/-!
## Existence of a reduced trip between two arbitrary group elements
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)


def Retreat (g : G) : Prop := ∀ a h, T.Goes (a*g) h → T.Goes a h

theorem retreat_mul {x y : G} (hx : T.Retreat x) (hy : T.Retreat y) : T.Retreat (x*y) := by
  intro a h he
  rw [← mul_assoc] at he
  exact hx _ _ (hy _ _ he)

def steps : Subgroup G where
  carrier := {g | T.Retreat g ∧ T.Retreat g⁻¹}
  one_mem' := by
    have h : T.Retreat 1 := fun a _ ht => by rwa [mul_one] at ht
    exact ⟨h,by rw [inv_one];exact h⟩
  mul_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨T.retreat_mul hx hy,by rw [mul_inv_rev];exact T.retreat_mul hy' hx'⟩
  inv_mem' := by
    rintro x ⟨hx,hx'⟩
    exact ⟨hx',by rw [inv_inv];exact hx⟩

theorem reduced (a h : G) : T.Goes a h := by
  have he : T.steps = ⊤ := by
    apply T.P.gen
    · exact ⟨fun _ _ h => Goes.retreat true h,fun _ _ h => Goes.retreat false h⟩
    intro b
    exact ⟨fun _ _ h => Goes.back b h,by rw [← map_inv];exact fun _ _ h => Goes.back b⁻¹ h⟩
  have hh : a⁻¹*h ∈ T.steps := he.symm ▸ Subgroup.mem_top _
  exact hh.1 a h (Or.inl ⟨1,by rw [mul_inv_cancel_left,map_one,mul_one]⟩)

end Parafree.Coherence.Twin

end

/-!
## Local hypotheses for a finite-state drawing of a symmetric splitting
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Special Special.Graph
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)


variable {S : Type u}

structure Drawing (R : Graph S) (Q : Type u) [Group Q] where
  path : R.Travel G Q
  tag : Q → Bool → S
  pad : Q → Bool → R.Cox
  bound : ℕ
  inj : ∀ q, Function.Injective (fun a => path.run q (T.P.i a))
  qc : ∀ q, R.QC (Set.range fun a => path.run q (T.P.i a)) bound
  short : ∀ q s, R.gap (pad q s) 1 ≤ bound
  back : ∀ q s, tag (q * path.state (T.step s)) (!s) = tag q s
  jump : ∀ q s, path.run q (T.step s) * pad (q * path.state (T.step s)) (!s) =
    pad q s * R.gen (tag q s)
  stable : ∀ q s r t, ¬ R.adj (tag q s) (tag r t)
  separate : ∀ q s r t, tag q s ≠ tag r t →
    R.Clique (R.link (tag q s) ∩ R.link (tag r t))
  horizontal : ∀ q s t b k, k ∈ R.cuts (pad q s)
      (path.run q (T.P.i b) * pad (q * path.state (T.P.i b)) t) →
    ∀ r u, k.lab ≠ tag r u
  initial : ∀ q s b k, k ∈ R.cuts (pad q s) (path.run q (T.P.i b)) →
    k.lab ≠ tag q s
  orient : ∀ q s b t, tag q s = tag (q * path.state (T.P.i b)) t → s = t
  escape : ∀ q s b, b ∉ T.J s → tag q s = tag (q * path.state (T.P.i b)) s →
    ∃ k ∈ R.cuts (pad q s)
        (path.run q (T.P.i b) * pad (q * path.state (T.P.i b)) s),
      ¬ R.adj (tag q s) k.lab ∧ R.Clique (R.link (tag q s) ∩ R.link k.lab)

end Parafree.Coherence.Twin

end
