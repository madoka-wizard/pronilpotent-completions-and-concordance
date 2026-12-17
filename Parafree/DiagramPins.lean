module

public import Parafree.DiagramExtensionLaw
import Lean.Elab.Tactic.Omega

/-!
# A finite connected set of prefixes for all successive folds
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable [IsFreeGroup G] {U V W : Subgroup G} {P : Finset G} {n : ℕ}

namespace Diagram

variable {A : Finset ℕ} {E : Finset (Edge G)} {e b : Edge G} {w : ℕ → G}


open scoped Classical

theorem Edge.internal.mono {Q : Finset G} (h : e.internal P) (hs : P ⊆ Q) :
    e.internal Q := by
  obtain ⟨x,hx,y,hy,he⟩ := h
  exact ⟨x,hs hx,y,hs hy,he⟩

theorem Joined.ins {x y : G} (h : Joined P) (hx : x ∈ P) (i : Letter G)
    (hy : x * IsFreeGroup.of i = y ∨ y * IsFreeGroup.of i = x) : Joined (insert y P) := by
  intro C hc he
  have hold := h C hc fun e he' => he e (he'.mono (Finset.subset_insert _ _))
  have hm : x ∈ insert y P := Finset.mem_insert_of_mem hx
  have hn := Finset.mem_insert_self y P
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|hz
  · rcases hy with hy|hy
    · let e : Edge G := ⟨fun s => if s then .inl x else .inl z,i⟩
      exact (he e ⟨x,hm,z,hn,rfl,rfl,hy⟩).mp (hold x hx)
    let e : Edge G := ⟨fun s => if s then .inl z else .inl x,i⟩
    exact (he e ⟨z,hn,x,hm,rfl,rfl,hy⟩).mpr (hold x hx)
  exact hold _ hz

theorem Joined.include_mul (h : Joined P) {x : G} (hx : x ∈ P) (g : G) :
    ∃ Q : Finset G, P ⊆ Q ∧ Joined Q ∧ x*g ∈ Q := by
  obtain ⟨u,rfl⟩ := (IsFreeGroup.mulEquiv G).surjective g
  induction u using FreeGroup.induction_on generalizing x P with
  | C1 =>
    rw [map_one,mul_one];exact ⟨P,Finset.Subset.refl _,h,hx⟩
  | of i =>
    let y := x * IsFreeGroup.of i
    exact ⟨insert y P,Finset.subset_insert _ _,h.ins hx i (Or.inl rfl),Finset.mem_insert_self _ _⟩
  | inv_of i _ =>
    rw [map_inv]
    let y := x * (IsFreeGroup.of i)⁻¹
    have he : y * IsFreeGroup.of i = x := inv_mul_cancel_right _ _
    exact ⟨insert y P,Finset.subset_insert _ _,h.ins hx i (Or.inr he),Finset.mem_insert_self _ _⟩
  | mul a b ha hb =>
    obtain ⟨Q,h₁,hQ,hx'⟩ := ha h hx
    obtain ⟨R,h₂,hR,hx''⟩ := hb hQ hx'
    rw [map_mul,← mul_assoc]
    exact ⟨R,Finset.Subset.trans h₁ h₂,hR,hx''⟩

theorem joined_superset (S : Finset G) :
    ∃ P : Finset G, 1 ∈ P ∧ Joined P ∧ S ⊆ P := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{1},Finset.mem_singleton_self _,?_,Finset.empty_subset _⟩
    intro C hc _ x hx
    rw [Finset.mem_singleton.mp hx];exact hc
  | @insert a S _ ih =>
    obtain ⟨P,h₁,hP,hS⟩ := ih
    obtain ⟨Q,h,hQ,ha⟩ := hP.include_mul h₁ a
    rw [one_mul] at ha
    exact ⟨Q,h h₁,hQ,Finset.insert_subset ha (Finset.Subset.trans hS h)⟩

theorem pins_exist (hu : U.FG) : ∃ P : Finset G, Pins U P := by
  obtain ⟨S,hS⟩ := hu
  obtain ⟨P,h₁,hP,h⟩ := joined_superset S
  refine ⟨P,h₁,hP,?_⟩
  intro L hL
  rw [← hS]
  apply (Subgroup.closure_le _).mpr
  intro x hx
  have hm : x ∈ U := hS ▸ Subgroup.subset_closure hx
  simpa using hL x (h hx) 1 h₁ (by simpa using hm)

theorem Pins.inc (hp : Pins U P) {x y : G} (hx : x ∈ P) (hy : y ∈ P)
    (hg : Generates U W {x*y⁻¹}) : Pins W P := by
  refine ⟨hp.one,hp.joined,?_⟩
  intro L hL
  exact hg.least (hp.spans _ (fun p h₁ q h₂ h₃ => hL p h₁ q h₂ (hg.le h₃)))
    (Set.singleton_subset_iff.mpr (hL x hx y hy (hg.mem rfl)))

end Diagram

end Parafree.Coherence
