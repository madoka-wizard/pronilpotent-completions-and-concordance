module

public import Parafree.ProCovers
import Lean.Elab.Tactic.Omega

/-!
# Both expansions and freeness for an additional finite set of entries
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u

open Fractions

variable {α G : Type u} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {T : Tower G} {S : System T M} {m : ℕ} {A : Family M.act} {L : Window S m}

theorem prepare_list [Group.FG G] [Nontrivial G] (P : System T M) (A : Family M.act)
    (E : Finset M.D) (hE : ∀ x ∈ E, x ∈ hull M.act ⊤) :
    ∃ (m : ℕ) (L : Window P m), ∃ R : Prepared L A,
      ∀ x ∈ E, x ∈ P.ring 0 m ∧ ∀ t, L.Ready (x * M.act (R.r t)⁻¹) := by
  classical
  obtain ⟨S,hS,hf⟩ := Monoid.fg_iff.mp
    (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  let _ := hf.fintype
  let f : (A.I × S) ⊕ ↥E → M.D := Sum.elim (fun z => A.val z.1 z.2) Subtype.val
  have hm (t) : f t ∈ hull M.act ⊤ := by
    cases t with
    | inl z => exact A.mem _ _
    | inr z => exact hE z.val z.property
  obtain ⟨n,hn⟩ := P.simultaneous 0 f (fun t => P.eventual 0
    (by rw [T.start];exact hm _))
  obtain ⟨a,ha⟩ := exists_ne (1 : G)
  obtain ⟨j,hj⟩ := T.sep _ ha
  let m := max n j
  have hact (t : G) : M.act t ∈ P.ring 0 m :=
    P.ring_act m (by rw [T.start];exact Subgroup.mem_top t)
  have hi : ∀ i g, A.val i g ∈ P.ring 0 m :=
    A.propagate hS (fun z => z ∈ P.ring 0 m) (zero_mem _) (fun _ _ => add_mem)
      (fun t _ h => mul_mem (hact t) h) (fun i g hg =>
        P.mono 0 (le_max_left n j) (hn (.inl (i,⟨g,hg⟩))))
  obtain ⟨r,hr⟩ := System.right_reps (T.H m)
  let d (z : ((A.I × S) ⊕ ↥E) × (G ⧸ T.H m)) := f z.1 * M.act (r z.2)⁻¹
  let Y := (Set.finite_range d).toFinset
  have hy : ∀ z ∈ Y, z ∈ hull M.act ⊤ := by
    intro z hz
    obtain ⟨u,rfl⟩ := (Set.Finite.mem_toFinset _).mp hz
    exact mul_mem (hm _) (System.act_all _ _)
  have hne : ∃ t, t ∉ T.N m := ⟨a,fun ht => hj (T.antitone (le_max_right n j) ht)⟩
  obtain ⟨L,hL⟩ := Window.exists_for P hne Y hy
  refine ⟨m,L,⟨r,hr,hi,fun i g t => ?_⟩,?_⟩
  case refine_2 =>
    intro x hx
    refine ⟨P.mono 0 (le_max_left n j) (hn (.inr ⟨x,hx⟩)),fun t => ?_⟩
    exact hL _ ((Set.Finite.mem_toFinset _).mpr ⟨(.inr ⟨x,hx⟩,t),rfl⟩)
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
  exact hL _ ((Set.Finite.mem_toFinset _).mpr ⟨(.inl (i,⟨g,hg⟩),t),rfl⟩)



theorem Compatible.prepare_list [Group.FG G] [Nontrivial G] (h : Compatible e M)
    (A : Family M.act) (E : Finset M.D) (hE : ∀ x ∈ E, x ∈ hull M.act ⊤) :
    ∃ (T : Tower G) (S : System T M) (m : ℕ) (L : Window S m) (R : Prepared L A),
      IsFreeGroup L.W.char.ker ∧ OpenAt p e (T.H m) ∧
      ∀ x ∈ E, x ∈ S.ring 0 m ∧ ∀ t, L.Ready (x * M.act (R.r t)⁻¹) := by
  obtain ⟨T,hs,ht⟩ := h.system
  obtain ⟨m,L,R,he⟩ := Pro.prepare_list hs A E hE
  exact ⟨T,hs,m,L,R,kernel_free h.injective R,ht m,he⟩

end Parafree.Pro
