module

public import Parafree.CubeFundamental
public import Parafree.CoxLayer
import Lean.Elab.Tactic.Omega

/-!
# Signed corners and transport of outgoing edges
-/

@[expose] public section

noncomputable section

namespace Parafree.Special.Complex

open scoped Classical

universe u

variable {α V : Type u} (C : Complex α V) {x y z p q : V} {i j : α}
    {A B D E S U : Set α} {σ τ : α → Bool} {f g : Set α → V}

def Opens (x : V) (σ : α → Bool) (S : Set α) : Prop :=
  ∀ i ∈ S, ∃ y, C.edge x (i,σ i) y

/-- A path using each named direction once, in any order. -/
inductive Tour (x : V) (σ : α → Bool) : Set α → V → Prop
  | start : Tour x σ ∅ x
  | step {S : Set α} {i : α} {y z : V} :
      Tour x σ S y → i ∉ S → C.edge y (i,σ i) z → Tour x σ (insert i S) z

variable {C}

theorem shift {d e : Dir α} (hy : C.edge x d y) (hz : C.edge x e z)
    (ha : C.graph.adj d.1 e.1) : ∃ t, C.edge y e t ∧ C.edge z d t := by
  obtain ⟨t,ht,hu⟩ := C.square (C.reverse hy) hz ha
  have hh := C.reverse hu
  rw [flip_flip] at hh
  exact ⟨_,ht,hh⟩

theorem Tour.enabled (h : C.Tour x σ A y) (ha : A ⊆ S) (hc : C.graph.Clique S)
    (he : C.Opens x σ S) (hi : i ∈ S) (hn : i ∉ A) : ∃ z, C.edge y (i,σ i) z := by
  induction h with
  | start => exact he i hi
  | @step A j y z h hj hh ih =>
    obtain ⟨p,hp⟩ := ih (fun _ e => ha (Or.inr e)) (fun e => hn (Or.inr e))
    have hg : C.graph.adj j i := hc (ha (Or.inl rfl)) hi (fun e => hn (Or.inl e.symm))
    obtain ⟨q,hq,_⟩ := shift hh hp hg
    exact ⟨_,hq⟩

theorem tour_exists [Finite α] (hc : C.graph.Clique S)
    (he : C.Opens x σ S) (ha : A ⊆ S) : ∃ y, C.Tour x σ A y := by
  have hA := Set.toFinite A
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨_,.start⟩
  | @insert i B hn _ ih =>
    obtain ⟨z,hz⟩ := ih (fun _ e => ha (Or.inr e))
    obtain ⟨q,hq⟩ := hz.enabled (fun _ e => ha (Or.inr e)) hc he (ha (Or.inl rfl)) hn
    exact ⟨_,hz.step hn hq⟩

end Parafree.Special.Complex

end

/-!
## Cancelling all ambiguity in the order of the axes
-/

noncomputable section

namespace Parafree.Special.Complex

open scoped Classical

universe u

variable {α V : Type u} (C : Complex α V) {x y z p q : V} {i j : α}
    {A B D E S U : Set α} {σ τ : α → Bool} {f g : Set α → V}

variable {C}

theorem Tour.last (h : C.Tour x σ A y) (hc : C.graph.Clique A) (hi : i ∈ A) :
    ∃ z, C.Tour x σ (A \ {i}) z ∧ C.edge z (i,σ i) y := by
  induction h with
  | start => exact False.elim hi
  | @step B j p q h hj he ih =>
    rcases hi with hi|hi
    · change i = j at hi
      subst j
      have hh : insert i B \ {i} = B := by
        ext u
        by_cases ht : u = i
        · subst u; simp [hj]
        simp [ht]
      exact ⟨_,hh.symm ▸ h,he⟩
    obtain ⟨z,hz,hz'⟩ := ih (hc.mono (fun _ e => Or.inr e)) hi
    have hn : i ≠ j := fun e => hj (e ▸ hi)
    have h₁ : C.graph.adj i j := hc (Or.inr hi) (Or.inl rfl) hn
    obtain ⟨t,h₁,h₂⟩ := C.square hz' he h₁
    have hh : insert j B \ {i} = insert j (B \ {i}) := by
      ext u
      by_cases hu : u = j
      · subst u; simp [hn.symm]
      simp [hu]
    rw [hh]
    exact ⟨_,hz.step (fun e => hj e.1) h₁,h₂⟩

theorem Tour.unique (h : C.Tour x σ A y) (h' : C.Tour x σ A z)
    (hc : C.graph.Clique A) : y = z := by
  induction h generalizing z with
  | start =>
    generalize he : (∅ : Set α) = B at h'
    cases h' with
    | start => rfl
    | @step S i _ _ _ _ _ =>
      have hh : i ∈ (∅ : Set α) := he.symm ▸ Set.mem_insert i S
      exact False.elim hh
  | @step B i p q h hi he ih =>
    obtain ⟨u,hu,hu'⟩ := h'.last hc (show i ∈ insert i B from Or.inl rfl)
    have hh : insert i B \ {i} = B := by
      ext t
      by_cases ht : t = i
      · subst t; simp [hi]
      simp [ht]
    rw [hh] at hu
    obtain rfl := ih hu (hc.mono (fun _ e => Or.inr e))
    exact C.unique he hu'

end Parafree.Special.Complex

end

/-!
## All signed cubes and their faces
-/

noncomputable section

namespace Parafree.Special.Complex

open scoped Classical

universe u

variable {α V : Type u} (C : Complex α V) {x y z p q : V} {i j : α}
    {A B D E S U : Set α} {σ τ : α → Bool} {f g : Set α → V}

/-- The vertex with coordinates A depends only on the chosen axes S.
The signs give the outgoing directions at the empty corner. -/
structure Box (σ : α → Bool) (S : Set α) (f : Set α → V) : Prop where
  clique : C.graph.Clique S
  trim : ∀ A, f (A ∩ S) = f A
  along : ∀ A i, i ∈ S → i ∉ A → C.edge (f A) (i,σ i) (f (insert i A))

def face (D U : Set α) (f : Set α → V) (A : Set α) := f ((A ∩ D) ∪ U)

variable {C}

theorem Box.face (h : C.Box σ S f) (hd : D ⊆ S) (_hu : U ⊆ S)
    (he : ∀ i ∈ D, i ∉ U) :
    C.Box σ D (Complex.face D U f) := by
  refine ⟨h.clique.mono hd,?_,?_⟩
  · intro A
    simp [Complex.face,Set.inter_assoc]
  intro A i hi hn
  have hh : (insert i A ∩ D) ∪ U = insert i ((A ∩ D) ∪ U) := by
    ext j
    by_cases hj : j = i
    · subst j; simp [hi]
    simp [hj]
  unfold Complex.face
  rw [hh]
  exact h.along _ _ (hd hi) (fun e => e.elim (fun h => hn h.1) (he _ hi))

theorem Box.tour [Finite α] (h : C.Box σ S f) (ha : A ⊆ S) :
    C.Tour (f ∅) σ A (f A) := by
  have hf := Set.toFinite A
  induction A, hf using Set.Finite.induction_on with
  | empty => exact .start
  | @insert i B hn _ ih =>
    exact (ih (fun _ e => ha (Or.inr e))).step hn (h.along _ _ (ha (Or.inl rfl)) hn)

theorem Box.ext [Finite α] (h : C.Box σ S f) (k : C.Box σ S g)
    (he : f ∅ = g ∅) : f = g := by
  funext A
  rw [← h.trim A,← k.trim A]
  have ha : A ∩ S ⊆ S := fun _ e => e.2
  have hh := h.tour ha
  rw [he] at hh
  exact hh.unique (k.tour ha) (h.clique.mono ha)

end Parafree.Special.Complex

end

/-!
## Extending a signed clique of edge germs to its unique cube
-/

noncomputable section

namespace Parafree.Special.Complex

open scoped Classical

universe u

variable {α V : Type u} (C : Complex α V) {x y z p q : V} {i j : α}
    {A B D E S U : Set α} {σ τ : α → Bool} {f g : Set α → V}

variable {C}

theorem fill [Finite α] (hc : C.graph.Clique S) (he : C.Opens x σ S) :
    ∃! f, C.Box σ S f ∧ f ∅ = x := by
  have hh (A : Set α) : ∃ v, C.Tour x σ (A ∩ S) v :=
    tour_exists hc he (fun _ e => e.2)
  choose f hf using hh
  have hx : f ∅ = x := by
    have hu := hf ∅
    rw [Set.empty_inter] at hu
    exact hu.unique .start (hc.mono (Set.empty_subset S))
  have h : C.Box σ S f := by
    refine ⟨hc,?_,?_⟩
    · intro A
      have ha := hf (A ∩ S)
      rw [Set.inter_assoc,Set.inter_self] at ha
      exact ha.unique (hf A) (hc.mono (fun _ e => e.2))
    intro A i hi hn
    have hn' : i ∉ A ∩ S := fun e => hn e.1
    obtain ⟨p,hp⟩ := (hf A).enabled (fun _ e => e.2) hc he hi hn'
    have h₁ : insert i A ∩ S = insert i (A ∩ S) := by
      ext j
      by_cases hj : j = i
      · subst j; simp [hi]
      simp [hj]
    have hz := hf (insert i A)
    rw [h₁] at hz
    have h₂ : insert i (A ∩ S) ⊆ S := by
      rintro j (rfl|e)
      · exact hi
      exact e.2
    exact ((hf A).step hn' hp).unique hz (hc.mono h₂) ▸ hp
  exact ⟨f,⟨h,hx⟩,fun g hg => hg.1.ext h (hg.2.trans hx.symm)⟩

end Parafree.Special.Complex

end

/-!
## Reflecting a subset of the cube coordinates
-/

noncomputable section

namespace Parafree.Special.Complex

open scoped Classical

universe u

variable {α V : Type u} (C : Complex α V) {x y z p q : V} {i j : α}
    {A B D E S U : Set α} {σ τ : α → Bool} {f g : Set α → V}

def toggle (U A : Set α) := {i | (i ∈ U ∧ i ∉ A) ∨ (i ∉ U ∧ i ∈ A)}
def twist (U : Set α) (σ : α → Bool) (i : α) := if i ∈ U then !(σ i) else σ i
def reflect (U : Set α) (f : Set α → V) (A : Set α) := f (toggle U A)

@[simp] theorem toggle_zero (U : Set α) : toggle U ∅ = U := by ext; simp [toggle]
@[simp] theorem toggle_all (U : Set α) : toggle U U = ∅ := by
  ext i
  simp [toggle]

@[simp] theorem toggle_twice (U A : Set α) : toggle U (toggle U A) = A := by
  ext i
  by_cases h : i ∈ U <;> simp [toggle,h]

@[simp] theorem twist_twice (U : Set α) (σ : α → Bool) : twist U (twist U σ) = σ := by
  funext i
  by_cases h : i ∈ U <;> simp [twist,h]

@[simp] theorem reflect_twice (U : Set α) (f : Set α → V) :
    reflect U (reflect U f) = f := by funext A; simp [reflect]

theorem toggle_trim (U A S : Set α) (hu : U ⊆ S) :
    toggle U (A ∩ S) = toggle U A ∩ S := by
  ext i
  by_cases h : i ∈ U
  · simp [toggle,h,hu h]
  simp [toggle,h]

theorem toggle_in (h : i ∈ U) (hn : i ∉ A) :
    toggle U A = insert i (toggle U (insert i A)) := by
  ext j
  by_cases hj : j = i
  · subst j; simp [toggle,h,hn]
  simp [toggle,hj]

theorem toggle_out (h : i ∉ U) (A : Set α) :
    toggle U (insert i A) = insert i (toggle U A) := by
  ext j
  by_cases hj : j = i
  · subst j; simp [toggle,h]
  simp [toggle,hj]

end Parafree.Special.Complex

end

/-!
## Edge directions after reorienting the cube
-/

noncomputable section

namespace Parafree.Special.Complex

open scoped Classical

universe u

variable {α V : Type u} (C : Complex α V) {x y z p q : V} {i j : α}
    {A B D E S U : Set α} {σ τ : α → Bool} {f g : Set α → V}

variable {C}

theorem Box.turn (h : C.Box σ S f) (hu : U ⊆ S) :
    C.Box (twist U σ) S (reflect U f) := by
  refine ⟨h.clique,?_,?_⟩
  · intro A
    rw [reflect,reflect,toggle_trim _ _ _ hu,h.trim]
  intro A i hi hn
  by_cases he : i ∈ U
  · have hm : i ∉ toggle U (insert i A) := by simp [toggle,he]
    have hh := C.reverse (h.along _ _ hi hm)
    rw [← toggle_in he hn] at hh
    rw [reflect,reflect,twist,if_pos he]
    exact hh
  have hm : i ∉ toggle U A := by simp [toggle,he,hn]
  rw [reflect,reflect,twist,if_neg he,toggle_out he]
  exact h.along _ _ hi hm

theorem Box.opens (h : C.Box σ S f) (hu : U ⊆ S) : C.Opens (f U) (twist U σ) S := by
  intro i hi
  have hh := (h.turn hu).along ∅ i hi (by simp)
  rw [reflect,toggle_zero] at hh
  exact ⟨_,hh⟩

theorem Box.ext_at [Finite α] (h : C.Box σ S f) (k : C.Box σ S g)
    (hu : U ⊆ S) (he : f U = g U) : f = g := by
  have hh := (h.turn hu).ext (k.turn hu) (by simp only [reflect,toggle_zero,he])
  simpa only [reflect_twice] using congrArg (reflect U) hh

theorem fill_at [Finite α] (hu : U ⊆ S) (hc : C.graph.Clique S)
    (he : C.Opens x (twist U σ) S) :
    ∃! f, C.Box σ S f ∧ f U = x := by
  obtain ⟨f,⟨hf,hx⟩,_⟩ := fill hc he
  have hh := hf.turn hu
  rw [twist_twice] at hh
  have hi : reflect U f U = x := by rw [reflect,toggle_all,hx]
  exact ⟨_,⟨hh,hi⟩,fun g hg => hg.1.ext_at hh hu (hg.2.trans hi.symm)⟩

end Parafree.Special.Complex

end

/-!
## Cells and the link condition for the map to the Salvetti complex
-/

noncomputable section

namespace Parafree.Special.Complex

open scoped Classical

universe u

variable {α V : Type u} (C : Complex α V) {x y z p q : V} {i j : α}
    {A B D E S U : Set α} {σ τ : α → Bool} {f g : Set α → V}

def positive (_ : α) := true

/-- A positive cell includes its entire parametrisation, even if some vertices coincide. -/
def cell (S : Set α) (f : Set α → V) := C.Box positive S f

def Cells := {p : Set α × (Set α → V) // C.cell p.1 p.2}

instance finite_cells [Finite α] [Finite V] : Finite C.Cells := by
  unfold Cells
  infer_instance

/-- A labelled corner of the Salvetti complex is given by a clique S and the
subset U of its negatively oriented axes. If the edges of this corner lift
at x, then the whole corner lifts uniquely. -/
def FullLinks : Prop :=
  ∀ (x : V) (S U : Set α), U ⊆ S → C.graph.Clique S →
    (C.Opens x (twist U positive) S ↔
      ∃! f, C.cell S f ∧ f U = x)

theorem full_links [Finite α] : C.FullLinks := by
  intro x S U hu hc
  constructor
  · exact fill_at hu hc
  rintro ⟨f,⟨hf,rfl⟩,_⟩
  exact Box.opens hf hu

def ClosedFaces : Prop :=
  ∀ (S D U : Set α) (f : Set α → V), C.cell S f → D ⊆ S → U ⊆ S →
    (∀ i ∈ D, i ∉ U) → C.cell D (face D U f)

theorem closed_faces : C.ClosedFaces :=
  fun _ _ _ _ h hd hu he => Box.face h hd hu he

end Parafree.Special.Complex

end

/-!
## Every square move takes place on a two-dimensional cube
-/

noncomputable section

namespace Parafree.Special.Complex

open scoped Classical

universe u

variable {α V : Type u} (C : Complex α V) {x y z p q : V} {i j : α}
    {A B D E S U : Set α} {σ τ : α → Bool} {f g : Set α → V}

/-- The opposite sides have the indicated parallel directions. -/
def AllSquares : Prop :=
  ∀ (x y z p : V) (d e : Dir α), C.edge x d y → C.edge y e z →
    C.graph.adj d.1 e.1 → C.edge x e p → C.edge p d z →
      ∃ (U : Set α) (f : Set α → V), U ⊆ {d.1,e.1} ∧ C.cell {d.1,e.1} f ∧
        twist U positive d.1 = d.2 ∧ twist U positive e.1 = e.2 ∧
        reflect U f ∅ = x ∧ reflect U f {d.1} = y ∧
        reflect U f {e.1} = p ∧ reflect U f {d.1,e.1} = z

theorem two_clique (he : C.graph.adj i j) : C.graph.Clique {i,j} := by
  rintro a (rfl|ha) b (rfl|hb) hn
  · exact False.elim (hn rfl)
  · change b = j at hb
    exact hb.symm ▸ he
  · change a = j at ha
    exact ha.symm ▸ C.graph.sym he
  exact False.elim (hn ((show a = j from ha).trans (show b = j from hb).symm))

theorem all_squares [Finite α] : C.AllSquares := by
  rintro x y z p ⟨i,s⟩ ⟨j,t⟩ h₁ _h₂ he h₃ h₄
  have hn : i ≠ j := by
    intro e
    subst j
    exact C.graph.loopless i he
  let U := {a : α | (a = i ∧ s = false) ∨ (a = j ∧ t = false)}
  have hu : U ⊆ {i,j} := by
    rintro a (h|h)
    · exact Or.inl h.1
    exact Or.inr h.1
  let σ := twist U positive
  have hi : σ i = s := by cases s <;> simp [σ,twist,positive,U,hn]
  have hj : σ j = t := by cases t <;> simp [σ,twist,positive,U,hn.symm]
  have hc : C.graph.Clique {i,j} := C.two_clique he
  have ho : C.Opens x σ {i,j} := by
    rintro a (ha|ha)
    · change a = i at ha
      rw [ha,hi];exact ⟨_,h₁⟩
    change a = j at ha
    rw [ha,hj];exact ⟨_,h₃⟩
  obtain ⟨f,⟨hf,hx⟩,_⟩ := fill_at hu hc ho
  have hh : C.Box σ {i,j} (reflect U f) := hf.turn hu
  have hz : reflect U f ∅ = x := by rw [reflect,toggle_zero,hx]
  have hy : reflect U f {i} = y := by
    have := hh.along ∅ i (by simp) (by simp)
    rw [hz,hi] at this
    simpa using C.unique this h₁
  have hp : reflect U f {j} = p := by
    have := hh.along ∅ j (by simp) (by simp)
    rw [hz,hj] at this
    simpa using C.unique this h₃
  have h₅ := hh.along {j} i (by simp) hn
  rw [hp,hi] at h₅
  exact ⟨U,f,hu,hf,hi,hj,hz,hy,hp,C.unique h₅ h₄⟩

end Parafree.Special.Complex

end

/-!
## The finite cubical and edge homotopy version of compact specialness
-/

namespace Parafree

open Special

universe u

variable {G : Type u} [Group G] {r : ℕ}

/-- The cliques at a vertex are all realised by unique corners, the set of cells
is finite, and the group is the group of based edge paths modulo spurs and squares. -/
def HasFiniteSpecialComplex (G : Type u) [Group G] : Prop :=
  ∃ (α V : Type u) (_ : Finite α) (_ : Finite V) (C : Complex α V) (o : V),
    Finite C.Cells ∧ C.ClosedFaces ∧ C.FullLinks ∧ C.AllSquares ∧
    (∀ y, Nonempty (EdgePath C o y)) ∧ Nonempty (Fundamental C o ≃* G)

theorem compactSpecial_iff : CompactSpecial G ↔ HasFiniteSpecialComplex G := by
  constructor
  · rintro ⟨α,V,hα,hV,h⟩
    obtain ⟨C,o,hc,hg⟩ := model_iff.mp h
    exact ⟨α,V,hα,hV,C,o,inferInstance,C.closed_faces,C.full_links,C.all_squares,hc,hg⟩
  rintro ⟨α,V,hα,hV,C,o,_,_,_,_,hc,hg⟩
  exact ⟨α,V,hα,hV,model_iff.mpr ⟨C,o,hc,hg⟩⟩

theorem VirtuallyCompactSpecial.finite_complex (h : VirtuallyCompactSpecial G) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ HasFiniteSpecialComplex H := by
  obtain ⟨H,hi,hh⟩ := h
  exact ⟨H,hi,compactSpecial_iff.mp hh⟩

end Parafree
