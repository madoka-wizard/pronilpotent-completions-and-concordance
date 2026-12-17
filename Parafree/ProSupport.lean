module

public import Parafree.ProFunctor
public import Parafree.MagnusSummary
import Lean.Elab.Tactic.Omega

/-!
# Finite projections separate all nonzero nilpotent coordinates
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {p : ℕ}

variable {α : Type u}

theorem finite_letters (x : FreeGroup α) :
    ∃ S : Finset α, ∀ f : FreeGroup α →* FreeGroup α,
      (∀ a ∈ S, f (FreeGroup.of a) = FreeGroup.of a) → f x = x := by
  classical
  induction x with
  | C1 => exact ⟨∅,fun f _ => map_one f⟩
  | of i => exact ⟨{i},fun _ h => h _ (Finset.mem_singleton_self _)⟩
  | inv_of i h =>
    obtain ⟨S,hS⟩ := h
    exact ⟨S,fun f h => by rw [map_inv,hS f h]⟩
  | mul x y h k =>
    obtain ⟨S,hS⟩ := h
    obtain ⟨T,hT⟩ := k
    exact ⟨S ∪ T,fun f h => by
      rw [map_mul,hS f (fun a ha => h _ (Finset.mem_union_left _ ha)),
        hT f (fun a ha => h _ (Finset.mem_union_right _ ha))]⟩

open Magnus

theorem finite_retraction (x : FreeGroup α) :
    ∃ (r : ℕ) (f : FreeGroup α →* F r) (g : F r →* FreeGroup α), g (f x) = x := by
  classical
  obtain ⟨S,hS⟩ := finite_letters x
  let r := Fintype.card ↥S
  let e : ↥S ≃ Fin r := Fintype.equivFin _
  let f : FreeGroup α →* F r := FreeGroup.lift
    (fun a => if h : a ∈ S then FreeGroup.of (e ⟨a,h⟩) else 1)
  let g : F r →* FreeGroup α := FreeGroup.lift (fun b => FreeGroup.of (e.symm b).val)
  refine ⟨r,f,g,hS (g.comp f) ?_⟩
  intro a ha
  simp [f,g,ha]

theorem finite_coordinate {n : ℕ} {x : Completion (FreeGroup α)}
    (hx : proj _ n x ≠ 1) :
    ∃ (r : ℕ) (f : FreeGroup α →* F r), proj _ n (induced f x) ≠ 1 := by
  obtain ⟨a,ha⟩ := approx x n
  obtain ⟨r,f,g,hg⟩ := finite_retraction a
  refine ⟨r,f,fun he => hx ?_⟩
  rw [proj_induced,ha n le_rfl,onStage_quot] at he
  rw [ha n le_rfl,← hg,← onStage_quot,he,map_one]

theorem finite_projection {x : Completion (FreeGroup α)} (hx : x ≠ 1) :
    ∃ (r : ℕ) (f : FreeGroup α →* F r), induced f x ≠ 1 := by
  obtain ⟨i,hi⟩ := separate hx
  obtain ⟨r,f,hf⟩ := finite_coordinate hi
  exact ⟨r,f,fun e => hf (e ▸ map_one _)⟩

end Parafree.Pro
