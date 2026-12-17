module

public import Parafree.MagnusReduction
import Lean.Elab.Tactic.Omega

/-!
# Integral Magnus filtration of a free group

The argument uses collection with a changing alphabet. Each step removes
at least one word from the bounded prefix hull. It gives the extra
information that the least word of the first nonzero degree is Lyndon.
-/

@[expose] public section

namespace Parafree.Magnus

universe u

variable {α : Type u} [LinearOrder α] [Finite α]
variable {S : Set (Entry α)} {N : ℕ} {x : Entry α} {g : FreeGroup α}

theorem Code.alternative (hS : Code S N) (hg : g ∈ generated S N) :
    g ∈ lowerCentral (FreeGroup α) N ∨ ∃ w ∈ hull S N, Leads g w := by
  generalize he : (hull S N).ncard = m
  induction m using Nat.strong_induction_on generalizing S g with
  | h m ih =>
    rcases S.eq_empty_or_nonempty with hem | hn
    · left
      simpa [hem,generated] using hg
    obtain ⟨x,hx⟩ := hS.exists_first hn
    obtain ⟨k,y,hy,rfl⟩ := hS.collect hx hg
    have reduce := ih _ ((hS.decrease hx).trans_eq he) (hS.next hx) hy rfl
    rcases eq_or_ne k 0 with rfl | hk
    · rw [zpow_zero,one_mul]
      exact reduce.imp_right fun ⟨w,hw,h⟩ => ⟨w,(hS.hull_ssubset hx).1 hw,h⟩
    right
    have hlead := (hS.lead x hx.mem).zpow hk
    rcases reduce with h | ⟨w,hw,h⟩
    · exact ⟨x.word,hS.first_mem hx,
        hlead.mul_right (later_of_mem h (hS.bound _ hx.mem))⟩
    have heq : x.word ≠ w := fun e => hS.not_mem_next hx (e.symm ▸ hw)
    rcases hlead.mul h heq with h' | h'
    · exact ⟨x.word,hS.first_mem hx,h'⟩
    exact ⟨w,(hS.hull_ssubset hx).1 hw,h'⟩

def initial (α : Type u) : Set (Entry α) :=
  Set.range (fun i : α => (⟨[i],FreeGroup.of i⟩ : Entry α))

theorem initial_code (α : Type u) [LinearOrder α] (h : 0 < N) : Code (initial α) N := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact leads_letter i
  · rintro _ ⟨i,rfl⟩
    exact h
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hp
    change [i] <+: [j] at hp
    have e : i = j := by
      obtain ⟨t,he⟩ := hp
      exact (List.cons.inj he).1
    rw [e]

omit [LinearOrder α] [Finite α] in
theorem mem_initial (g : FreeGroup α) (N : ℕ) : g ∈ generated (initial α) N := by
  induction g with
  | C1 => exact Subgroup.one_mem _
  | of i => exact val_mem_generated N (show (⟨[i],FreeGroup.of i⟩ : Entry α) ∈ initial α
      from ⟨i,rfl⟩)
  | inv_of _ h => exact Subgroup.inv_mem _ h
  | mul _ _ h h' => exact Subgroup.mul_mem _ h h'

theorem leads_of_not_mem (h : g ∉ lowerCentral (FreeGroup α) N) :
    ∃ w : List α, w.length ≤ N ∧ Leads g w := by
  have hn : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hp
    · exact False.elim (h (Subgroup.mem_top _))
    exact hp
  obtain ⟨w,hw,hl⟩ := ((initial_code α hn).alternative (mem_initial g N)).resolve_left h
  exact ⟨w,hw.1,hl⟩

theorem mem_lower_iff : g ∈ lowerCentral (FreeGroup α) N ↔ Deep g (N+1) := by
  refine ⟨deep_of_mem, ?_⟩
  intro hd
  by_contra hn
  obtain ⟨w,hw,hl⟩ := leads_of_not_mem hn
  exact hl.nonzero (hd w (by omega))

theorem leads_of_depth (hm : g ∈ weight (FreeGroup α) N)
    (hn : g ∉ lowerCentral (FreeGroup α) N) :
    ∃ w : List α, w.length = N ∧ Leads g w := by
  obtain ⟨w,hw,hl⟩ := leads_of_not_mem hn
  have h : N-1+1 ≤ w.length :=
    le_of_not_gt (fun h => hl.nonzero (deep_of_mem hm w h))
  exact ⟨w,by omega,hl⟩

omit [Finite α] in
theorem coeff_eq_of_rel {x y : FreeGroup α} (h : x⁻¹*y ∈ lowerCentral (FreeGroup α) N)
    {w : List α} (hw : w.length ≤ N) : coeff x w = coeff y w := by
  have hd := deep_of_mem h
  have e := coeff_mul_of_deep x _ (deep_one x) hd w (by omega)
  rw [mul_inv_cancel_left, hd w (by omega), add_zero] at e
  exact e.symm

end Parafree.Magnus
