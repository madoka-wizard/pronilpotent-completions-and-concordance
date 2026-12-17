module

public import Parafree.TreeSplitting
import Lean.Elab.Tactic.Omega

/-!
# Relative lifting for a group acting on a tree
-/

@[expose] public section

namespace Parafree

universe u v w

open MulAction

variable {K : Type u} [Group K] {V : Type v} [MulAction K V]
  {F : Type w} [Group F] {π : F →* K}

theorem OrbitSection.pointed (K : Type u) [Group K] [MulAction K V] (w : V) :
    ∃ s : OrbitSection K V, s.base w = w ∧ s.move w = 1 := by
  classical
  let s := OrbitSection.choose K V
  let b (v : V) := if s.base v = s.base w then w else s.base v
  have hb (g : K) (v : V) : b (g • v) = b v := by simp [b,s.base_smul]
  have hw : b w = w := by simp [b]
  have he (v : V) : ∃ t : K, t • b v = v ∧ (v = w → t = 1) := by
    rcases eq_or_ne v w with rfl | hn
    · exact ⟨1,by simpa using hw,fun _ => rfl⟩
    by_cases h : s.base v = s.base w
    · refine ⟨s.move v * (s.move w)⁻¹,?_,fun h => False.elim (hn h)⟩
      rw [show b v = w by simp [b,h],mul_smul,
        show (s.move w)⁻¹ • w = s.base w from inv_smul_eq_iff.mpr (s.move_base w).symm,
        ← h,s.move_base]
    exact ⟨s.move v,by simp [b,h,s.move_base],fun h => False.elim (hn h)⟩
  choose t ht ht' using he
  exact ⟨⟨b,t,hb,ht⟩,hw,ht' w rfl⟩

theorem RootedTree.relative_split (T : RootedTree V) [MulAction K T.Edge]
    (hc : T.Compatible K) (hπ : Function.Surjective π)
    (he : ∀ e : T.Edge, stabilizer K e = ⊥) (w : V)
    (f : V → K → F) (hf : ∀ v g, g • v = v → π (f v g) = g)
    (hm : ∀ v g k, g • v = v → k • v = v → f v (g*k) = f v g * f v k) :
    ∃ (ρ : K →* F) (s : OrbitSection K V) (P : V → F),
      (∀ k, π (ρ k) = k) ∧ (∀ v, π (P v) = s.move v) ∧
      (∀ k v, k • v = v → ρ k = P v * f (s.base v) (s.delta k v) * (P v)⁻¹) ∧
      ∀ k, k • w = w → ρ k = f w k := by
  obtain ⟨s,hbase,hmove⟩ := OrbitSection.pointed K w
  let c : VertexCocycle π V :=
    { move := s.move
      val := fun g v => f (s.base v) (s.delta g v)
      project := fun k v => hf _ _ (mem_stabilizer_iff.mp (s.delta_mem k v))
      mul := fun g k v => by
        rw [s.delta_mul, s.base_smul]
        exact hm (s.base v) (s.delta g (k • v)) (s.delta k v)
          (by rw [← s.base_smul k v]; exact mem_stabilizer_iff.mp (s.delta_mem g (k • v)))
          (mem_stabilizer_iff.mp (s.delta_mem k v)) }
  obtain ⟨Q,hQ,hQ'⟩ := c.integrate T hc hπ he
  let P (v : V) := (Q w)⁻¹ * Q v
  have hw : P w = 1 := inv_mul_cancel _
  have hp (v : V) : π (P v) = s.move v := by
    dsimp only [P]
    rw [map_mul,map_inv,hQ,hQ]
    change (s.move w)⁻¹ * s.move v = _
    rw [hmove,inv_one,one_mul]
  let ρ (k : K) := P (k • T.root) * c.val k T.root * (P T.root)⁻¹
  have hρ (k : K) (v : V) : P (k • v) * c.val k v * (P v)⁻¹ = ρ k := by
    have e := congrArg (fun z => (Q w)⁻¹ * z * Q w) (hQ' k v)
    simpa only [P,ρ,mul_inv_rev,inv_inv,mul_assoc] using e
  have hm' (k l : K) : ρ (k*l) = ρ k * ρ l := by
    rw [← hρ k (l • T.root),← hρ l T.root,← hρ (k*l) T.root, mul_smul,c.mul]
    simp only [mul_assoc,inv_mul_cancel_left]
  refine ⟨MonoidHom.mk' ρ hm',s,P,?_,hp,?_,?_⟩
  · intro k
    change π (ρ k) = k
    rw [← hρ k w,map_mul,map_mul,map_inv,c.project,hp,hp]
    change s.move (k • w) * ((s.move (k • w))⁻¹ * k * s.move w) * (s.move w)⁻¹ = k
    simp [mul_assoc]
  · intro k v hk
    change ρ k = _
    rw [← hρ k v,hk]
  · intro k hk
    change ρ k = _
    rw [← hρ k w,hk,hw,inv_one,one_mul,mul_one]
    change f (s.base w) (s.delta k w) = _
    simp [OrbitSection.delta,hbase,hmove,hk]

end Parafree
