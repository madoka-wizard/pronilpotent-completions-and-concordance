module

public import Parafree.Corners
public import Parafree.AffineTree
import Lean.Elab.Tactic.Omega

/-!
# The free orbit of a nested cut
-/

@[expose] public section

namespace Parafree.Cuts

universe u

variable {G : Type u} [Group G] {A : Set G}

def wall (A : Set G) (t : G) : Set G := {x | t⁻¹*x ∈ A}

theorem mem_wall {t x : G} : x ∈ wall A t ↔ t⁻¹*x ∈ A := Iff.rfl

@[simp] theorem wall_one (A : Set G) : wall A 1 = A := by ext; simp [mem_wall]

@[simp] theorem wall_mul (A : Set G) (s t : G) :
    wall A (s*t) = wall (wall A t) s := by ext; simp [mem_wall,mul_assoc]

theorem wall_compl (A : Set G) (s : G) : wall Aᶜ s = (wall A s)ᶜ := rfl

theorem boundary_wall (A : Set G) (t g : G) :
    boundary (wall A t) g = (fun x => t*x) '' boundary A g := by
  ext x
  constructor
  · intro h
    refine ⟨t⁻¹*x,?_,mul_inv_cancel_left _ _⟩
    simpa [mem_boundary,mem_wall,mul_assoc] using h
  · rintro ⟨y,hy,rfl⟩
    simpa [mem_boundary,mem_wall,mul_assoc] using hy

theorem cost_wall (A : Set G) (t g : G) : cost (wall A t) g = cost A g := by
  rw [cost,boundary_wall,cost]
  exact Set.InjOn.ncard_image (fun _ _ _ _ h => mul_left_cancel h)

/-- Both sides of the cut are infinite, and all translates are nested. -/
structure WallSystem (A : Set G) : Prop where
  almost : Almost A
  pos : A.Infinite
  neg : Aᶜ.Infinite
  nested : ∀ s t, Nested (wall A s) (wall A t)

theorem exists_walls [Group.FG G] {D : Set (Set G)} (h : D.Nonempty) (hd : Admissible D)
    (ht : ∀ A ∈ D, ∀ t, wall A t ∈ D) : ∃ A ∈ D, WallSystem A := by
  obtain ⟨C,hc⟩ := Stage.exists_optimal h hd.almost
  obtain ⟨A,ha⟩ := C.exists_mem
  have ha' := C.sub ha
  have hw (t : G) : wall A t ∈ C.cuts :=
    (C.stable ha ha (ht _ ha' t) ha' (fun g => by rw [cost_wall])).1
  exact ⟨A,ha',hd.almost _ ha',hd.large _ ha',hd.large _ (hd.compl _ ha'),
    fun s t => C.nested hc hd (hw s) (hw t)⟩

theorem WallSystem.finite_separation (h : WallSystem A) (x y : G) :
    {t | ¬ (x ∈ wall A t ↔ y ∈ wall A t)}.Finite := by
  apply ((h.almost (x⁻¹*y)).image (fun u => x*u⁻¹)).subset
  intro t ht
  refine ⟨t⁻¹*x,?_,by simp⟩
  simpa [mem_boundary,mem_wall,mul_assoc] using ht

theorem WallSystem.faithful (h : WallSystem A) (hf : NoFiniteSubgroups G)
    {t : G} (ht : wall A t = A) : t = 1 := by
  let H : Subgroup G :=
    { carrier := {u | wall A u = A}
      one_mem' := wall_one _
      mul_mem' := by
        intro a b ha hb
        change wall A b = A at hb
        change wall A (a*b) = A
        rw [wall_mul,hb]
        exact ha
      inv_mem' := by
        intro a ha
        change wall A a = A at ha
        change wall A a⁻¹ = A
        have e := wall_mul A a⁻¹ a
        rw [inv_mul_cancel,wall_one,ha] at e
        exact e.symm }
  obtain ⟨x,hx⟩ := h.pos.nonempty
  obtain ⟨y,hy⟩ := h.neg.nonempty
  have hsub : (↑H : Set G) ⊆ {u | ¬ (x ∈ wall A u ↔ y ∈ wall A u)} := by
    intro u hu
    change wall A u = A at hu
    change ¬ (x ∈ wall A u ↔ y ∈ wall A u)
    rw [hu]
    exact fun he => hy (he.mp hx)
  have he := hf H ((h.finite_separation x y).subset hsub).to_subtype
  have hm : t ∈ H := ht
  rwa [he,Subgroup.mem_bot] at hm

theorem WallSystem.distinct (h : WallSystem A) (hf : NoFiniteSubgroups G)
    {s t : G} (he : wall A s = wall A t ∨ wall A s = (wall A t)ᶜ) : s = t := by
  let u := t⁻¹*s
  have hu : wall A u = A ∨ wall A u = Aᶜ := by
    change wall A (t⁻¹*s) = A ∨ wall A (t⁻¹*s) = Aᶜ
    rw [wall_mul]
    rcases he with he | he
    · left; rw [he,← wall_mul,inv_mul_cancel,wall_one]
    · right; rw [he,wall_compl,← wall_mul,inv_mul_cancel,wall_one]
  have hu2 : wall A (u*u) = A := by
    rw [wall_mul]
    rcases hu with hu | hu
    · rw [hu,hu]
    rw [hu,wall_compl,hu,compl_compl]
  have he2 : u ^ 2 = 1 := by rw [pow_two]; exact h.faithful hf hu2
  have hfin : IsOfFinOrder u := isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,he2⟩
  have hm : u ∈ Subgroup.zpowers u := Subgroup.mem_zpowers _
  have hbot := hf (Subgroup.zpowers u) hfin.finite_zpowers.to_subtype
  rw [hbot,Subgroup.mem_bot] at hm
  exact (inv_mul_eq_one.mp hm).symm

end Parafree.Cuts
