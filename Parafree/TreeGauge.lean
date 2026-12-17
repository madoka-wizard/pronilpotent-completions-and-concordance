module

public import Parafree.PullbackSection
public import Parafree.FixedExtension
import Lean.Elab.Tactic.Omega

/-!
# Gluing vertex solutions over a tree
-/

@[expose] public section

namespace Parafree.Almost

universe u v w z b
open MulAction

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {F : Type b} [Group F] {π : F →* G} {K : Type u} [Group K] {q : K →* G}

variable {I : Type w} [MulAction G I] {Z : Type z} {W : World G V I Z}
  {H : Subgroup G} {C : ActionLift π V}

variable {X : Type*} [MulAction K X]

theorem gauge_at_point (ρ : K →* F) (s : OrbitSection K X) (P : X → F)
    (hp : ∀ v, π (P v) = q (s.move v))
    (f : ∀ v : X, stabilizer K v →* F)
    (hf : ∀ v, C.Solves (q.comp (stabilizer K v).subtype) (f v))
    (hρ : ∀ k v, k • v = v → ρ k = P v * f (s.base v) ⟨_,s.delta_mem k v⟩ * (P v)⁻¹)
    (x : V) (v : X) (h : ∀ k, q k • x = x → k • v = v) :
    ∃ a : F, π a = 1 ∧ ∀ k : K, q k • x = x → a * C.val (q k) x = ρ k * a := by
  let t := q (s.move v)
  let z := t⁻¹ • x
  have ht : t • z = x := smul_inv_smul _ _
  obtain ⟨B,hB,hb⟩ := (hf (s.base v)).gauge
  refine ⟨P v * B z * (C.val t z)⁻¹,?_,?_⟩
  · rw [map_mul,map_mul,map_inv,C.proj,hB,hp,mul_one]
    exact mul_inv_cancel _
  intro k hk
  have hv := h k hk
  let l : stabilizer K (s.base v) := ⟨_,s.delta_mem k v⟩
  have hl : t * q l.val = q k * t := by
    change q (s.move v) * q (s.delta k v) = q k * q (s.move v)
    rw [← map_mul,← map_mul]
    simp [OrbitSection.delta,hv,mul_assoc]
  have hz : q l.val • z = z := by
    apply MulAction.injective t
    change t • (q l.val • z) = t • z
    rw [← mul_smul,hl,mul_smul,ht,hk]
  have hc : C.val (q k) x * C.val t z = C.val t z * C.val (q l.val) z := by
    have e := congrArg (fun r => C.val r z) hl
    simpa only [C.mul,ht,hz] using e.symm
  have he : B (q l.val • z) * C.val (q l.val) z = f (s.base v) l * B z := hb l z
  rw [hz] at he
  rw [hρ k v hv]
  apply mul_right_cancel (b := C.val t z)
  simp only [mul_assoc,hc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  rw [he]

theorem glue_solutions (W : World G V I Z) (hf : NoFiniteSubgroups G)
    (hi : Function.Injective q) (hπ : Function.Surjective π)
    (T : RootedTree X) [MulAction K T.Edge] (hc : T.Compatible K)
    (he : ∀ e : T.Edge, stabilizer K e = ⊥) (w : X)
    (cover : ∀ x ∈ W.core q.range, ∃ v : X, ∀ k, q k • x = x → k • v = v)
    (f : ∀ v : X, stabilizer K v →* F)
    (hs : ∀ v, C.Solves (q.comp (stabilizer K v).subtype) (f v)) :
    ∃ ρ : K →* F, C.Solves q ρ ∧
      ∀ k (hk : k • w = w), ρ k = f w ⟨k,mem_stabilizer_iff.mpr hk⟩ := by
  obtain ⟨ρ,s,P,hρ,hP,hval,hbase⟩ := lift_prescribed q T hc hπ he w f
    (fun v k => (hs v).proj k)
  refine ⟨ρ,C.solves_on_core W hf hi ρ hρ ?_,hbase⟩
  intro x hx
  obtain ⟨v,hv⟩ := cover x hx
  exact gauge_at_point ρ s P hP f hs hval x v hv

end Parafree.Almost
