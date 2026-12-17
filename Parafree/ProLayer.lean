module

public import Parafree.ProBrackets
import Lean.Elab.Tactic.Omega

/-!
# Every last-layer error is one product of commutators with prescribed first entries
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w

open scoped commutatorElement

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {ι : Type w} {n m : ℕ}

structure Generates (s : List ι) (a : ι → G) : Prop where
  distinct : s.Nodup
  span : Subgroup.closure (a '' {i | i ∈ s}) = ⊤

variable {s : List ι} {a : ι → G}

theorem Generates.map (ha : Generates s a) {f : G →* Q} (hf : Function.Surjective f) :
    Generates s (f ∘ a) := by
  refine ⟨ha.distinct,top_unique ?_⟩
  let L := Subgroup.closure ((f ∘ a) '' {i | i ∈ s})
  have h : ⊤ ≤ L.comap f := by
    rw [← ha.span,Subgroup.closure_le]
    rintro _ ⟨i,hi,rfl⟩
    exact Subgroup.subset_closure ⟨i,hi,rfl⟩
  intro y _
  obtain ⟨x,rfl⟩ := hf y
  exact h (Subgroup.mem_top x)

def adjust (hn : lowerCentral G (n+2) = ⊥) (s : List ι) (a : ι → G) :
    (ι → ↥(lowerCentral G n)) →* G where
  toFun v := brackets s a (fun i => (v i).val)
  map_one' := brackets_one s a
  map_mul' _ v := brackets_update hn s a _ _ (fun i => (v i).property)

theorem Generates.solve_last (ha : Generates s a) (hn : lowerCentral G (n+2) = ⊥)
    {x : G} (hx : x ∈ lowerCentral G (n+1)) :
    ∃ v : ι → G, (∀ i, v i ∈ lowerCentral G n) ∧ brackets s a v = x := by
  classical
  let f := adjust hn s a
  have h : lowerCentral G (n+1) ≤ f.range := by
    change ⁅lowerCentral G n, ⊤⁆ ≤ f.range
    rw [Subgroup.commutator_comm,Subgroup.commutator_le]
    intro b hb y hy
    rw [← ha.span] at hb
    induction hb using Subgroup.closure_induction with
    | mem b hb =>
      obtain ⟨i,hi,rfl⟩ := hb
      refine ⟨fun j => ⟨if j = i then y else 1,by split <;> first | exact hy | exact Subgroup.one_mem _⟩,?_⟩
      exact brackets_single ha.distinct hi a y
    | one => simp [commutatorElement_def]
    | mul z t _ _ hz ht =>
      rw [commutator_fst, (bracket_last hn hy t z).symm.eq,mul_inv_cancel_right]
      exact f.range.mul_mem ht hz
    | inv z _ hz =>
      have h := commutator_fst z⁻¹ z y
      rw [inv_mul_cancel, (bracket_last hn hy z z⁻¹).symm.eq,mul_inv_cancel_right] at h
      have e : ⁅z,y⁆ * ⁅z⁻¹,y⁆ = 1 := h.symm.trans (by simp [commutatorElement_def])
      rw [eq_inv_of_mul_eq_one_right e]
      exact f.range.inv_mem hz
  obtain ⟨v,hv⟩ := h hx
  exact ⟨fun i => (v i).val,fun i => (v i).property,hv⟩

theorem Generates.correction (ha : Generates s a)
    {x : Completion G} (hx : proj G (n+1) x = 1) :
    ∃ v : ι → G, (∀ i, v i ∈ lowerCentral G n) ∧
        quot G (n+2) (brackets s a v) = proj G (n+2) x := by
  let q := quot G (n+2)
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  obtain ⟨w,hw,he⟩ := (ha.map hq).solve_last (nil_stage G (n+2)) (proj_mem hx (Nat.le_succ _))
  have hl (i : ι) : ∃ v ∈ lowerCentral G n, q v = w i := by
    exact Subgroup.mem_map.mp (show w i ∈ (lowerCentral G n).map q by
      rw [Magnus.map_lower q hq]
      exact hw i)
  choose v hv hv' using hl
  refine ⟨v,hv,?_⟩
  rw [brackets_map,show quot G (n+2) ∘ v = w from funext hv']
  exact he

theorem Generates.improve (ha : Generates s a) {x : Completion G} {u : ι → G}
    (hu : quot G (n+1) (brackets s a u) = proj G (n+1) x) :
    ∃ v : ι → G, (∀ i, v i ∈ lowerCentral G n) ∧
      quot G (n+2) (brackets s a (fun i => u i * v i)) = proj G (n+2) x := by
  let y := (unit G (brackets s a u))⁻¹ * x
  have hy : proj G (n+1) y = 1 := by rw [map_mul,map_inv,proj_unit,hu,inv_mul_cancel]
  obtain ⟨v,hv,he⟩ := ha.correction hy
  unfold y at he
  rw [brackets_map,map_mul,map_inv,proj_unit,brackets_map] at he
  refine ⟨v,hv,?_⟩
  rw [brackets_map,show quot G (n+2) ∘ (fun i => u i * v i) =
    (fun i => (quot G (n+2) ∘ u) i * (quot G (n+2) ∘ v) i) from funext (fun i => map_mul _ _ _),
    brackets_update (nil_stage G (n+2)) s _ (quot G (n+2) ∘ u) (quot G (n+2) ∘ v) (fun i => lower_map _ _ (hv i)),
    he,mul_inv_cancel_left]

end Parafree.Pro
