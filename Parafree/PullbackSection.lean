module

public import Parafree.RelativeSplitting
import Lean.Elab.Tactic.Omega

/-!
# Relative lifting with a prescribed homomorphism to a larger group
-/

@[expose] public section

namespace Parafree.Almost

universe u v w z b
open MulAction

variable {G : Type u} [Group G] {K : Type v} [Group K] {F : Type w} [Group F]
  (q : K →* G) {π : F →* G}

def fiber (π : F →* G) : Subgroup (K × F) where
  carrier := {z | q z.1 = π z.2}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change q x.1 = π x.2 at hx
    change q y.1 = π y.2 at hy
    change q (x.1*y.1) = π (x.2*y.2)
    rw [map_mul,map_mul,hx,hy]
  inv_mem' {x} hx := by
    change q x.1 = π x.2 at hx
    change q x.1⁻¹ = π x.2⁻¹
    rw [map_inv,map_inv,hx]

variable {V : Type z} [MulAction K V]

theorem lift_prescribed (T : RootedTree V) [MulAction K T.Edge] (hc : T.Compatible K)
    (hπ : Function.Surjective π) (he : ∀ e : T.Edge, stabilizer K e = ⊥) (w : V)
    (f : ∀ v, stabilizer K v →* F)
    (hf : ∀ v k, π (f v k) = q k.val) :
    ∃ (ρ : K →* F) (s : OrbitSection K V) (P : V → F),
      (∀ k, π (ρ k) = q k) ∧ (∀ v, π (P v) = q (s.move v)) ∧
      (∀ k v, k • v = v → ρ k = P v * f (s.base v) ⟨_,s.delta_mem k v⟩ * (P v)⁻¹) ∧
      ∀ k (hk : k • w = w), ρ k = f w ⟨k,mem_stabilizer_iff.mpr hk⟩ := by
  classical
  let L := fiber q π
  let p := (MonoidHom.fst K F).comp L.subtype
  let b := (MonoidHom.snd K F).comp L.subtype
  have hp : Function.Surjective p := by
    intro k
    obtain ⟨y,hy⟩ := hπ (q k)
    exact ⟨⟨(k,y),hy.symm⟩,rfl⟩
  let d (v : V) (k : K) : L := if h : k ∈ stabilizer K v then
      ⟨(k,f v ⟨k,h⟩),(hf v ⟨k,h⟩).symm⟩ else 1
  have proj (v : V) (k : K) (hk : k • v = v) : p (d v k) = k := by
    unfold d
    rw [dif_pos (mem_stabilizer_iff.mpr hk)]
    rfl
  have mul (v : V) (a k : K) (ha : a • v = v) (hk : k • v = v) :
      d v (a*k) = d v a * d v k := by
    have ha' := mem_stabilizer_iff.mpr ha
    have hk' := mem_stabilizer_iff.mpr hk
    unfold d
    rw [dif_pos ha',dif_pos hk',dif_pos ((stabilizer K v).mul_mem ha' hk')]
    exact Subtype.ext (Prod.ext rfl (map_mul (f v) ⟨a,ha'⟩ ⟨k,hk'⟩))
  obtain ⟨r,s,a,hr,ha,hs,hw⟩ := T.relative_split hc hp he w d proj mul
  have comm (z : L) : π (b z) = q (p z) := z.property.symm
  refine ⟨b.comp r,s,b ∘ a,fun k => (comm (r k)).trans (congrArg q (hr k)),
    fun v => (comm (a v)).trans (congrArg q (ha v)),?_,?_⟩
  · intro k v hkv
    rw [MonoidHom.comp_apply,hs k v hkv,map_mul,map_mul,map_inv]
    unfold d
    rw [dif_pos (s.delta_mem k v)]
    rfl
  · intro k hk
    rw [MonoidHom.comp_apply,hw k hk]
    unfold d
    rw [dif_pos (mem_stabilizer_iff.mpr hk)]
    rfl

end Parafree.Almost
