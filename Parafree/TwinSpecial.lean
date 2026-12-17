module

public import Parafree.TwinDrawing
public import Parafree.TwinReduction
import Lean.Elab.Tactic.Omega

/-!
# Layers, doors and translation formulas
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.Twin.Drawing

open Special Special.Graph
open scoped Classical

universe u

variable {G S Q : Type u} [Group G] [Group Q] {T : Twin G} {R : Graph S}
variable (D : T.Drawing R Q) {n j : ℕ} {a b : T.P.B} {g h : G} {s t : Bool}
    {x y : R.Cox} {q : Q}


def pos (g : G) := D.path.run 1 g
def sheet (g : G) := D.path.sheet 1 T.P.i g
def localSheet (q : Q) := Set.range fun b => D.path.run q (T.P.i b)
def door (g : G) (s : Bool) : R.Door :=
  ⟨D.pos g * D.pad (D.path.state g) s,D.tag (D.path.state g) s⟩

theorem pos_mul (g h : G) : D.pos (g*h) =
    D.pos g * D.path.run (D.path.state g) h := by rw [pos,D.path.mul,one_mul];rfl

theorem src (g : G) (s : Bool) :
    (D.door g s).src = D.pos g * D.pad (D.path.state g) s := rfl
theorem label (g : G) (s : Bool) : (D.door g s).tag = D.tag (D.path.state g) s := rfl

theorem door_rev (g : G) (s : Bool) :
    D.door (g*T.step s) (!s) = (D.door g s).rev := by
  rw [door,D.pos_mul,map_mul,mul_assoc,D.jump,D.back,← mul_assoc]
  rfl

theorem door_shift (g : G) (b : T.P.B) (s : Bool) :
    (D.door (g*T.P.i b) s).src =
      D.pos g * (D.path.run (D.path.state g) (T.P.i b) *
        D.pad (D.path.state g * D.path.state (T.P.i b)) s) := by
  rw [D.src,D.pos_mul,map_mul,mul_assoc]

theorem sheet_mem (g : G) : D.pos g ∈ D.sheet g := D.path.at_one 1 T.P.i g

theorem sheet_step (g : G) (a : T.P.B) : D.pos (g*T.P.i a) ∈ D.sheet g := ⟨a,rfl⟩

theorem sheet_sub (g : G) : D.sheet g ⊆ Set.range D.pos := by
  rintro _ ⟨b,rfl⟩
  exact ⟨g*T.P.i b,rfl⟩

theorem sheet_eq (g : G) (a : T.P.B) : D.sheet (g*T.P.i a) = D.sheet g := by
  ext x
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨a*b,by simp only [map_mul,mul_assoc]⟩
  rintro ⟨b,rfl⟩
  exact ⟨a⁻¹*b,by simp only [map_mul,map_inv,mul_assoc,mul_inv_cancel_left]⟩

theorem sheet_qc (g : G) : R.QC (D.sheet g) D.bound := by
  apply (D.qc (D.path.state g)).move (D.pos g)
  · rintro _ ⟨b,rfl⟩
    exact ⟨b,D.pos_mul _ _⟩
  rintro _ ⟨b,rfl⟩
  change _ * D.pos (g * T.P.i b) ∈ _
  rw [D.pos_mul,inv_mul_cancel_left]
  exact ⟨b,rfl⟩

theorem sheet_ne (hg : g ≠ g*T.P.i b) : D.pos g ≠ D.pos (g*T.P.i b) := by
  intro e
  rw [D.pos_mul] at e
  have he : b = 1 := D.inj (D.path.state g) (by
    simp only [map_one,D.path.one]
    exact mul_left_cancel (e.symm.trans (mul_one _).symm))
  rw [he,map_one,mul_one] at hg
  exact hg rfl

end Parafree.Coherence.Twin.Drawing

end

/-!
## Transporting witnesses to arbitrary layers
-/

noncomputable section

namespace Parafree.Coherence.Twin.Drawing

open Special Special.Graph
open scoped Classical

universe u

variable {G S Q : Type u} [Group G] [Group Q] {T : Twin G} {R : Graph S}
variable (D : T.Drawing R Q) {n j : ℕ} {a b : T.P.B} {g h : G} {s t : Bool}
    {x y : R.Cox} {q : Q}


theorem shadow {h : R.Wall} (e : h ∈ R.cuts x y) (t : R.Cox) :
    ∃ k ∈ R.cuts (t*x) (t*y), k.lab = h.lab := by
  obtain ⟨l,rfl,hg⟩ := geodesic x y
  rw [← mul_assoc]
  exact (hg.translate t).of_label (lab_mem e)

theorem pull {h : R.Wall} {z : R.Cox} (e : h ∈ R.cuts (z*x) (z*y)) :
    ∃ k ∈ R.cuts x y, k.lab = h.lab := by
  simpa only [inv_mul_cancel_left] using shadow e z⁻¹

theorem on_side (g : G) (s : Bool) (a : T.P.B) : (D.door g s).pre (D.pos (g*T.P.i a)) := by
  by_contra hn
  have hh : (D.door g s).fence ∈ R.cuts (D.door g s).src (D.pos (g*T.P.i a)) := Ne.symm hn
  rw [D.src,D.pos_mul] at hh
  obtain ⟨k,hk,he⟩ := pull hh
  exact D.initial _ _ _ _ hk he

theorem other_side (g : G) (s : Bool) (a : T.P.B) :
    (D.door g s).post (D.pos (g*T.step s*T.P.i a)) := by
  have hh := D.on_side (g*T.step s) (!s) a
  rwa [D.door_rev,Door.rev_pre] at hh

theorem side_step {k : R.Wall}
    (hk : k ∈ R.cuts (D.door g s).src (D.door (g*T.P.i b) t).src) (r : Q) (u : Bool) :
    k.lab ≠ D.tag r u := by
  rw [D.door_shift,D.src] at hk
  obtain ⟨i,hi,he⟩ := pull hk
  rw [← he]
  exact D.horizontal _ _ _ _ _ hi r u

theorem fork (g : G) (s t : Bool) (b : T.P.B) (hc : s = t → b ∉ T.J s) :
    (D.door g s).rev.Separated (D.door (g*T.P.i b) t) := by
  let L := D.door g s
  let M := D.door (g*T.P.i b) t
  have hl : L.rev.post M.src := by
    rw [Door.rev_post]
    by_contra hn
    exact D.side_step (s := s) (t := t) (b := b) (g := g)
      (k := L.fence) (Ne.symm hn) _ _ rfl
  have hr : M.pre L.rev.dst := by
    rw [Door.rev_dst]
    by_contra hn
    exact D.side_step (s := s) (t := t) (b := b) (g := g)
      (k := M.fence) hn _ _ rfl
  have hs : ¬R.adj L.rev.tag M.tag := D.stable _ _ _ _
  by_cases he : L.rev.tag = M.tag
  · have hh : D.tag (D.path.state g) s =
        D.tag (D.path.state g * D.path.state (T.P.i b)) t := by
      rw [← map_mul];exact he
    have hu := D.orient _ _ _ _ hh
    subst t
    obtain ⟨k,hk,ha,hk'⟩ := D.escape _ _ _ (hc rfl) hh
    obtain ⟨i,hi,hi'⟩ := shadow hk (D.pos g)
    rw [← D.door_shift,← D.src] at hi
    have hn := D.side_step hi (D.path.state g) s
    have hn' : ¬ R.adj L.rev.tag i.lab := by rw [hi'];exact ha
    refine Door.separated_of_witness hl hr hs (h := i) ⟨?_,hn,?_,hn',?_,?_⟩
    · rw [Door.rev_dst];exact hi
    · rw [← he];exact hn
    · rw [← he];exact hn'
    rw [hi']
    exact hk'.mono (fun _ hx => ⟨hx.1.1,hx.2⟩)
  exact Door.separated_of_different hl hr hs he (D.separate _ _ _ _ he)

end Parafree.Coherence.Twin.Drawing

end

/-!
## Uniform comparison of the two layers at one wall
-/

noncomputable section

namespace Parafree.Coherence.Twin.Drawing

open Special Special.Graph
open scoped Classical

universe u

variable {G S Q : Type u} [Group G] [Group Q] {T : Twin G} {R : Graph S}
variable (D : T.Drawing R Q) {n j : ℕ} {a b : T.P.B} {g h : G} {s t : Bool}
    {x y : R.Cox} {q : Q}


theorem adjacent (g : G) (s t : Bool) (b : T.P.B) (hc : T.Clean s b t) :
    (D.door g s).Separated (D.door (g*T.step s*T.P.i b) t) := by
  have hh := D.fork (g*T.step s) (!s) t b (by
    intro e
    rw [e]
    exact hc e.symm)
  rwa [D.door_rev,Door.rev_rev] at hh

def localRoom (q : Q) (s : Bool) := R.residue (D.pad q s) (R.star (D.tag q s))

theorem stay (hz : D.path.state (T.P.i b) = 1)
    (hx : D.path.run q (T.P.i b) * D.pad q s ∈ D.localRoom q s) :
    b ∈ T.J s := by
  by_contra hn
  have he : D.tag q s = D.tag (q * D.path.state (T.P.i b)) s := by rw [hz,mul_one]
  obtain ⟨k,hk,h₁,_⟩ := D.escape q s b hn he
  have h₂ := D.horizontal q s s b k hk q s
  rw [hz,mul_one] at hk
  exact h₁ ((cuts_par hk (mem_residue.mp hx)).resolve_left h₂)

def NearOther (n : ℕ) (u : Q × Bool) (j : ℕ) : Prop :=
  ∀ p ∈ D.localRoom u.1 u.2,
    R.Near (D.path.sheet u.1 T.P.i 1) n p →
    R.Near (D.path.sheet u.1 T.P.i (T.step u.2)) j p

theorem near_other [Finite S] [Finite Q] (n : ℕ) : ∃ j, ∀ u, D.NearOther n u j := by
  apply Graph.bounded (D.NearOther n)
  · intro u i j h he p hp ha
    exact (he _ hp ha).mono h
  rintro ⟨q,s⟩
  exact D.path.finite_offsets q T.P.i (T.step s) (D.pad q s) (R.star (D.tag q s))
    (fun b hz hx => T.slide s b (D.stay hz hx)) n

theorem transfer (hc : ∀ u, D.NearOther n u j)
    (hx : x ∈ (D.door g s).room) (hn : R.Near (D.sheet g) n x) :
    R.Near (D.sheet (g*T.step s)) j x := by
  let t := D.pos g
  let q := D.path.state g
  have ha : t⁻¹*x ∈ D.localRoom q s := by
    change x ∈ R.residue (t*D.pad q s) (R.star (D.tag q s)) at hx
    rw [mem_residue,mul_inv_rev,mul_assoc] at hx
    exact hx
  have hb : R.Near (D.path.sheet q T.P.i 1) n (t⁻¹*x) := by
    apply hn.move
    rintro _ ⟨b,rfl⟩
    refine ⟨b,?_⟩
    change D.path.run q (1*T.P.i b) = t⁻¹*D.pos (g*T.P.i b)
    rw [one_mul,D.pos_mul,show t = D.pos g from rfl,inv_mul_cancel_left]
  have h := hc (q,s) _ ha hb
  have h' : R.Near (D.sheet (g*T.step s)) j (t*(t⁻¹*x)) := by
    apply h.move
    rintro _ ⟨b,rfl⟩
    refine ⟨b,?_⟩
    change D.pos (g*T.step s*T.P.i b) = t*D.path.run q (T.step s*T.P.i b)
    rw [mul_assoc,D.pos_mul]
  rwa [mul_inv_cancel_left] at h'

end Parafree.Coherence.Twin.Drawing

end

/-!
## Uniform junctions from a finite drawing
-/

noncomputable section

namespace Parafree.Coherence.Twin.Drawing

open Special Special.Graph
open scoped Classical

universe u

variable {G S Q : Type u} [Group G] [Group Q] {T : Twin G} {R : Graph S}
variable (D : T.Drawing R Q) {n j : ℕ} {a b : T.P.B} {g h : G} {s t : Bool}
    {x y : R.Cox} {q : Q}


theorem near_src (g : G) (s : Bool) : R.Near (D.sheet g) D.bound (D.door g s).src := by
  refine ⟨_,D.sheet_mem g,?_⟩
  have hh := (gap_left (D.pos g) (D.pad (D.path.state g) s) 1).le.trans (D.short _ _)
  rw [mul_one] at hh
  exact hh

theorem near_dst (g : G) (s : Bool) :
    R.Near (D.sheet (g*T.step s)) D.bound (D.door g s).dst := by
  have hh := D.near_src (g*T.step s) (!s)
  rwa [D.door_rev,Door.rev_src] at hh

theorem back_to_start (g : G) (a : T.P.B) (s : Bool) :
    (D.door (g*T.P.i a) s).pre (D.pos g) := by
  have hh := D.on_side (g*T.P.i a) s a⁻¹
  rwa [map_inv,mul_inv_cancel_right] at hh

variable (hc : ∀ u, D.NearOther (gateBound S D.bound) u j)

include hc


theorem junction (g : G) (s : Bool) :
    R.Junction (Set.range D.pos) D.bound j (D.sheet g) (D.door g s)
      (D.sheet (g*T.step s)) where
  left := D.sheet_qc _
  right := D.sheet_qc _
  incl := D.sheet_sub _
  incl' := D.sheet_sub _
  src := D.near_src _ _
  dst := D.near_dst _ _
  to_right := fun _ hx hn => D.transfer hc hx hn
  to_left := by
    intro x hx hn
    have hh := D.transfer (g := g*T.step s) (s := !s) hc
      (x := x) (by rwa [D.door_rev,Door.rev_room]) hn
    rwa [T.step_rev,mul_inv_cancel_right] at hh

end Parafree.Coherence.Twin.Drawing

end

/-!
## A reduced trip gives an ordered route of walls
-/

noncomputable section

namespace Parafree.Coherence.Twin.Drawing

open Special Special.Graph
open scoped Classical

universe u

variable {G S Q : Type u} [Group G] [Group Q] {T : Twin G} {R : Graph S}
variable (D : T.Drawing R Q) {n j : ℕ} {a b : T.P.B} {g h : G} {s t : Bool}
    {x y : R.Cox} {q : Q}

variable (hc : ∀ u, D.NearOther (gateBound S D.bound) u j)

include hc


theorem itinerary (ht : T.Trip g s h) :
    ∃ M B, R.Route (Set.range D.pos) D.bound j (D.sheet g) (D.door g s) M B ∧
      M.post (D.pos h) ∧ D.pos h ∈ B := by
  induction ht with
  | last g s b =>
    exact ⟨_,_,Route.single (D.junction hc g s),D.other_side g s b,D.sheet_step _ _⟩
  | next g s b t hcl _ ih =>
    obtain ⟨M,B,hr,hm,hb⟩ := ih
    rw [D.sheet_eq] at hr
    exact ⟨M,B,Route.cons (D.junction hc g s) (D.adjacent g s t b hcl) hr,hm,hb⟩

theorem atlas : R.Atlas D.pos D.bound j := by
  constructor
  intro a b hn
  rcases T.reduced a b with ⟨b,rfl⟩|⟨b',s,ht⟩
  · exact Or.inl ⟨D.sheet_ne hn,_,D.sheet_sub a,D.sheet_mem a,D.sheet_step a b,D.sheet_qc a⟩
  obtain ⟨M,B,hr,hm,hb⟩ := D.itinerary hc ht
  rw [D.sheet_eq] at hr
  exact Or.inr ⟨_,_,M,B,hr,D.back_to_start a b' s,hm,D.sheet_mem a,hb⟩

end Parafree.Coherence.Twin.Drawing

end

/-!
## Specialness follows from a finite drawing
-/

noncomputable section

namespace Parafree.Coherence.Twin.Drawing

open Special Special.Graph
open scoped Classical

universe u

variable {G S Q : Type u} [Group G] [Group Q] {T : Twin G} {R : Graph S}
variable (D : T.Drawing R Q) {n j : ℕ} {a b : T.P.B} {g h : G} {s t : Bool}
    {x y : R.Cox} {q : Q}


include D in
theorem special [Finite Q] [Finite S] : VirtuallyCompactSpecial G := by
  obtain ⟨_,hc⟩ := D.near_other (gateBound S D.bound)
  exact D.path.special (q := 1) (D.atlas hc)

end Parafree.Coherence.Twin.Drawing

end
