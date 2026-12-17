module

public import Parafree.ProCofinal
public import Parafree.TowerLimit
import Lean.Elab.Tactic.Omega

/-!
# A compatible separating tower on each finitely generated subgroup
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z

variable {α G J : Type u} [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

open Fractions

variable {e : G →* P α}

theorem tower [Group.FG G] (he : Function.Injective e) (hp : p.Prime) :
    ∃ T : Tower G, T.H = steps e p ∧ T.N = cores e p := by
  classical
  let U := steps e p
  let _ : ∀ i, (U i).FiniteIndex := fun i => (open_steps e hp i).finiteIndex
  choose d b' using fun i => full_free hp (e.comp (U i).subtype)
  let b (i : ℕ) := Classical.choice (b' i)
  let c (i : ℕ) (g : U i) :=
    (b i (QuotientGroup.mk' (fullKernel (e.comp (U i).subtype) p) g)).toAdd
  let w (i : ℕ) (x : G) (n : ℕ) :=
    if h : x ∈ U i then if hn : n < d i then c i ⟨x,h⟩ ⟨n,hn⟩ else 0 else 0
  refine ⟨⟨U,cores e p,fun i => inferInstance,fun i => inferInstance,
    fun i => inferInstance,rfl,steps_desc e p,cores_desc e p,
    cores_le e p,?_,w,?_,?_⟩,rfl,rfl⟩
  · intro x hx
    obtain ⟨i,hi⟩ := steps_sep he hp x hx
    exact ⟨i,fun h => hi (cores_le _ _ _ h)⟩
  · intro i x hx y hy
    have hm : c i ⟨x*y,(U i).mul_mem hx hy⟩ = c i ⟨x,hx⟩ + c i ⟨y,hy⟩ := by
      change c i ((⟨x,hx⟩ : U i) * ⟨y,hy⟩) = _
      unfold c
      rw [map_mul,map_mul]
      rfl
    funext n
    by_cases hn : n < d i
    · simp [w,hx,hy,(U i).mul_mem hx hy,hn,hm]
    simp [w,hx,hy,(U i).mul_mem hx hy,hn]
  · intro i x hx
    have hc : w i x = 0 ↔ c i ⟨x,hx⟩ = 0 := by
      constructor
      · intro hz
        funext n
        simpa [w,hx,show n.val < d i from n.isLt] using congrFun hz n.val
      intro hz
      funext n
      simp [w,hx,hz]
    rw [hc,cores,coresAt,mem_mapped hx]
    change b i (QuotientGroup.mk' (fullKernel (e.comp (U i).subtype) p) ⟨x,hx⟩) = 1 ↔ _
    rw [map_eq_one_iff _ (b i).injective]
    exact QuotientGroup.eq_one_iff _


theorem Tower_data [Group.FG G] (he : Function.Injective e) (hp : p.Prime) :
    ∃ T : Tower G, (∀ i, OpenAt p e (T.H i)) ∧ (∀ i, ClosedAt p e (T.N i)) ∧
      ∀ H, OpenAt p e H → ∃ i, T.H i ≤ H := by
  obtain ⟨T,ht,hn⟩ := tower he hp
  exact ⟨T,by rw [ht]; exact open_steps e hp,by rw [hn]; exact closed_cores e hp,
    by rw [ht];exact fun _ h => h.cofinal hp⟩

end Parafree.Pro
