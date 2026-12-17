module

public import Parafree.CutEquivariance
public import Parafree.FiniteCross
import Lean.Elab.Tactic.Omega

/-!
# Simultaneous integrality and a common denominator for all derivative values
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

variable {P : System T M} {m : ℕ} {a b g t : G} {x y : M.D}

variable {A : Family M.act} {L : Window P m}

theorem Family.propagate (A : Family M.act) {S : Set G} (hS : Submonoid.closure S = ⊤)
    (Q : M.D → Prop) (hz : Q 0) (ha : ∀ a b, Q a → Q b → Q (a+b))
    (hl : ∀ (g : G) x, Q x → Q (M.act g*x))
    (h : ∀ i g, g ∈ S → Q (A.val i g)) (i : A.I) (g : G) : Q (A.val i g) := by
  have hg : g ∈ Submonoid.closure S := by rw [hS];exact Submonoid.mem_top g
  induction hg using Submonoid.closure_induction with
  | mem t ht => exact h i t ht
  | one =>
    have he := A.cross i 1 1
    rw [one_mul,map_one,one_mul] at he
    have hu : A.val i 1 = 0 := (add_right_cancel ((zero_add (A.val i 1)).trans he)).symm
    rw [hu]
    exact hz
  | mul t u _ _ h₁ h₂ =>
    rw [A.cross i]
    exact ha _ _ h₁ (hl _ _ h₂)

structure Prepared (L : Window P m) (A : Family M.act) where
  r : (G ⧸ T.H m) → G
  reps : ∀ g, ∃ t, ∃ h ∈ T.H m, g = h*r t
  integral : ∀ i g, A.val i g ∈ P.ring 0 m
  ready : ∀ i g t, L.Ready (A.val i g * M.act (r t)⁻¹)

theorem prepare [Group.FG G] [Nontrivial G] (P : System T M) (A : Family M.act) :
    ∃ (m : ℕ) (L : Window P m), Nonempty (Prepared L A) := by
  classical
  obtain ⟨S,hS,hf⟩ := Monoid.fg_iff.mp
    (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  let _ := hf.fintype
  let f (z : A.I × S) := A.val z.1 z.2
  obtain ⟨n,hn⟩ := P.simultaneous 0 f (fun t => P.eventual 0
    (by rw [T.start];exact A.mem _ _))
  obtain ⟨a,ha⟩ := exists_ne (1 : G)
  obtain ⟨j,hj⟩ := T.sep _ ha
  let m := max n j
  have hact (t : G) : M.act t ∈ P.ring 0 m :=
    P.ring_act m (by rw [T.start];exact Subgroup.mem_top t)
  have hi : ∀ i g, A.val i g ∈ P.ring 0 m :=
    A.propagate hS (fun z => z ∈ P.ring 0 m) (zero_mem _) (fun _ _ => add_mem)
      (fun t _ h => mul_mem (hact t) h) (fun i g hg =>
        P.mono 0 (le_max_left n j) (hn (i,⟨g,hg⟩)))
  obtain ⟨r,hr⟩ := System.right_reps (T.H m)
  let d (z : (A.I × S) × (G ⧸ T.H m)) := f z.1 * M.act (r z.2)⁻¹
  let Y := (Set.finite_range d).toFinset
  have hy : ∀ z ∈ Y, z ∈ hull M.act ⊤ := by
    intro z hz
    obtain ⟨u,rfl⟩ := (Set.Finite.mem_toFinset _).mp hz
    exact mul_mem (A.mem _ _) (System.act_all _ _)
  have hne : ∃ t, t ∉ T.N m := ⟨a,fun ht => hj (T.antitone (le_max_right n j) ht)⟩
  obtain ⟨L,hL⟩ := Window.exists_for P hne Y hy
  refine ⟨m,L,⟨r,hr,hi,fun i g t => ?_⟩⟩
  apply A.propagate hS (fun z => L.Ready (z*M.act (r t)⁻¹)) _ _ _ _ i g
  · rw [zero_mul]
    exact ⟨zero_mem _,by rw [zero_mul];exact .zero⟩
  · intro x y hx hy
    rw [add_mul]
    exact hx.add hy
  · intro b x hx
    rw [mul_assoc]
    exact hx.left b
  intro i g hg
  exact hL _ ((Set.Finite.mem_toFinset _).mpr ⟨((i,⟨g,hg⟩),t),rfl⟩)


namespace Prepared

variable (R : Prepared L A)

abbrev Index (_L : Window P m) (A : Family M.act) := A.I × (G ⧸ T.H m) × Bool

noncomputable def entry (g : G) (z : Index L A) : M.D :=
  A.val z.1 g * M.act (R.r z.2.1)⁻¹

theorem entry_mul (g h : G) (z : Index L A) :
    R.entry (g*h) z = R.entry g z + M.act g * R.entry h z := by
  simp only [entry,A.cross z.1 g h,add_mul,mul_assoc]

theorem entry_mem (g : G) (z : Index L A) : R.entry g z ∈ hull M.act ⊤ :=
  (R.ready _ _ _).1

theorem entry_integral (g : G) (z : Index L A) : R.entry g z ∈ P.ring 0 m :=
  mul_mem (R.integral _ _) (P.ring_act m (by rw [T.start];exact Subgroup.mem_top _))

end Prepared

end Parafree.Fractions
