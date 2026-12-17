module

public import Parafree.Configurations
import Lean.Elab.Tactic.Omega

/-!
# Lifting the action groupoid and making the lift constant in the vertex
-/

@[expose] public section

namespace Parafree.Almost

universe u v w z b
open MulAction

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {F : Type b} [Group F] {π : F →* G} {K : Type u} [Group K] {q : K →* G}


structure ActionLift (π : F →* G) (V : Type v) [MulAction G V] where
  val : G → V → F
  proj : ∀ g v, π (val g v) = g
  mul : ∀ g k v, val (g*k) v = val g (k • v) * val k v

theorem actionLift_nonempty (hπ : Function.Surjective π)
    (h : ∀ v : V, IsFreeGroup (stabilizer G v)) : Nonempty (ActionLift π V) := by
  obtain ⟨c⟩ := vertexCocycle_nonempty hπ h
  choose t ht using fun v => hπ (c.move v)
  refine ⟨⟨fun g v => t (g • v) * c.val g v * (t v)⁻¹,?_,?_⟩⟩
  · intro g v
    rw [map_mul,map_mul,map_inv,c.project,ht,ht]
    simp [mul_assoc]
  intro g k v
  rw [c.mul,mul_smul]
  simp [mul_assoc]

namespace ActionLift

variable (C : ActionLift π V)

@[simp] theorem one (v : V) : C.val 1 v = 1 := by
  have e := C.mul 1 1 v
  rw [one_mul,one_smul] at e
  exact mul_right_cancel (e.symm.trans (one_mul _).symm)

theorem inv (g : G) (v : V) : C.val g⁻¹ (g • v) = (C.val g v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← C.mul,inv_mul_cancel,C.one]

structure Solves (q : K →* G) (ρ : K →* F) : Prop where
  proj : ∀ k, π (ρ k) = q k
  gauge : ∃ P : V → F, (∀ v, π (P v) = 1) ∧
    ∀ k v, P (q k • v) * C.val (q k) v = ρ k * P v

theorem solves_of_stabilizers (ρ : K →* F) (hp : ∀ k, π (ρ k) = q k)
    (h : ∀ v : V, ∃ a : F, π a = 1 ∧
      ∀ k : K, q k • v = v → a * C.val (q k) v = ρ k * a) :
    C.Solves q ρ := by
  let _ : MulAction K V := MulAction.compHom V q
  let s := OrbitSection.choose K V
  have hs (v : V) : q (s.move v) • s.base v = v := s.move_base v
  choose a ha he using h
  let P (v : V) := ρ (s.move v) * a (s.base v) * (C.val (q (s.move v)) (s.base v))⁻¹
  refine ⟨hp,P,fun v => ?_,fun k v => ?_⟩
  · simp [P,hp,ha,C.proj]
  have hb : s.base (q k • v) = s.base v := s.base_smul k v
  let d := s.delta k v
  have hd : q d • s.base v = s.base v := mem_stabilizer_iff.mp (s.delta_mem k v)
  have heq : s.move (q k • v) * d = k * s.move v := by
    change s.move (k • v) * s.delta k v = _
    simp [OrbitSection.delta,mul_assoc]
  have hh : C.val (q (s.move (q k • v))) (s.base v) * C.val (q d) (s.base v) =
      C.val (q k) v * C.val (q (s.move v)) (s.base v) := by
    have e := congrArg (fun t => C.val (q t) (s.base v)) heq
    simpa only [map_mul,C.mul,hd,hs] using e
  have e := he (s.base v) d hd
  apply mul_right_cancel (b := C.val (q (s.move v)) (s.base v))
  simp only [P,hb,mul_assoc,inv_mul_cancel, mul_one,← hh,inv_mul_cancel_left]
  rw [← mul_assoc, mul_assoc (ρ (s.move (q k • v))), e]
  simp only [← mul_assoc,← map_mul,heq]

variable {I : Type w} [MulAction G I] {Z : Type z}

theorem solves_on_core (W : World G V I Z) (hf : NoFiniteSubgroups G)
    (hi : Function.Injective q) (ρ : K →* F) (hp : ∀ k, π (ρ k) = q k)
    (h : ∀ v ∈ W.core q.range, ∃ a : F, π a = 1 ∧
      ∀ k : K, q k • v = v → a * C.val (q k) v = ρ k * a) :
    C.Solves q ρ := by
  apply C.solves_of_stabilizers ρ hp
  intro v
  by_cases hv : v ∈ W.core q.range
  · exact h v hv
  refine ⟨1,map_one _,fun k hk => ?_⟩
  have hfin : (↑(q.range ⊓ stabilizer G v) : Set G).Finite :=
    Classical.byContradiction fun he => hv (W.core_of_infinite_stabilizer he)
  have hm : q k ∈ q.range ⊓ stabilizer G v :=
    ⟨(q.rangeRestrict k).property,mem_stabilizer_iff.mpr hk⟩
  rw [hf _ hfin.to_subtype,Subgroup.mem_bot] at hm
  have h1 := hi (hm.trans q.map_one.symm)
  simp [h1,C.one]

end ActionLift

end Parafree.Almost
