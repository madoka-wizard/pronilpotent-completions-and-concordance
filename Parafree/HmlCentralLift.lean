module

public import Parafree.HmlCoboundary
public import Parafree.HmlEquations
import Lean.Elab.Tactic.Omega

/-!
# Central extensions and the relative lifting argument
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Acyclic

open Surface

variable {E G Q : Type} [Group E] [Group G] [Group Q] {F : Type} [Group F]

theorem closed_of_primitive {A : Type} [AddCommGroup A] {π : E →* G}
    (hp : Function.Surjective π) {c : G → G → A} (u : E → A)
    (hu : ∀ x y, u (x*y) = u x + u y + c (π x) (π y)) : Closed c := by
  intro x y z
  obtain ⟨a,rfl⟩ := hp x
  obtain ⟨b,rfl⟩ := hp y
  obtain ⟨d,rfl⟩ := hp z
  have he := congrArg u (mul_assoc a b d)
  rw [hu,hu,hu,hu,map_mul,map_mul] at he
  calc
    _ = (u a + (u b + u d + c (π b) (π d)) + c (π a) (π b * π d)) -
        (u a + u b + c (π a) (π b) + u d + c (π a * π b) (π d)) := by abel
    _ = 0 := sub_eq_zero.mpr he.symm

variable [Module.Free ℤ (Ab G)] [Subsingleton (second ℤ G)] {π : E →* G}

theorem extend_central (hp : Function.Surjective π) (q : E →* Q)
    (hq : ∀ k ∈ π.ker, q k ∈ Subgroup.center Q) :
    ∃ d : E →* Subgroup.center Q, ∀ k ∈ π.ker, (d k).val = q k := by
  choose s hs using hp
  let z (x : E) : Subgroup.center Q :=
    ⟨q x * (q (s (π x)))⁻¹,by
      rw [← map_inv,← map_mul]
      exact hq _ (by rw [MonoidHom.mem_ker,map_mul,map_inv,hs,mul_inv_cancel])⟩
  let c (a b : G) : Additive (Subgroup.center Q) := Additive.ofMul (z (s a * s b))
  let u (x : E) := Additive.ofMul (z x)
  have hu (x y : E) : u (x*y) = u x + u y + c (π x) (π y) := by
    apply Additive.toMul.injective
    change z (x*y) = z x * z y * z (s (π x) * s (π y))
    apply Subtype.ext
    have hc := Subgroup.mem_center_iff.mp (z y).property ((q (s (π x)))⁻¹)
    simp only [Subgroup.coe_mul,z,map_mul,hs]
    change (q (s (π x)))⁻¹ * (q y * (q (s (π y)))⁻¹) = _ at hc
    rw [mul_assoc (q x) _ (q y * _),hc]
    simp only [z,mul_assoc,inv_mul_cancel_left]
  obtain ⟨f,hf⟩ := Central.coboundary (closed_of_primitive (fun x => ⟨s x,hs x⟩) u hu)
  let d : E →* Subgroup.center Q :=
    MonoidHom.mk' (fun x => (u x + f (π x)).toMul) (by
      intro x y
      apply Additive.ofMul.injective
      change u (x*y) + f (π (x*y)) = (u x + f (π x)) + (u y + f (π y))
      rw [hu,hf,map_mul]
      abel)
  refine ⟨d,?_⟩
  intro k hk
  have hd : d k = (⟨q k,hq k hk⟩ : Subgroup.center Q) * d 1 := by
    change z k * (f (π k)).toMul = _ * (z 1 * (f (π 1)).toMul)
    rw [← mul_assoc,MonoidHom.mem_ker.mp hk,map_one]
    congr 1
    apply Subtype.ext
    simp only [z,MonoidHom.mem_ker.mp hk,map_one,Subgroup.coe_mul,one_mul]
  rw [hd,map_one,mul_one]

theorem extend_relative (hp : Function.Surjective π) (q : E →* Q)
    (hq : ∀ k ∈ π.ker, q k ∈ Subgroup.center Q) (r : F →* E)
    (e : G →* Completion F) (he : ∀ a, e (π (r a)) = unit F a) :
    ∃ d : E →* Subgroup.center Q, (∀ a, d (r a) = 1) ∧ ∀ k ∈ π.ker, (d k).val = q k := by
  obtain ⟨d,hd⟩ := extend_central hp q hq
  obtain ⟨g,_,hg⟩ := extend_nil (d.comp r)
  refine ⟨d / g.comp (e.comp π),?_,?_⟩
  · intro a
    change d (r a) / g (e (π (r a))) = 1
    rw [he,hg,MonoidHom.comp_apply,div_self']
  intro k hk
  change (d k / g (e (π k))).val = q k
  rw [MonoidHom.mem_ker.mp hk,map_one,map_one,div_one,hd _ hk]

end Parafree.Pro.Homology.Acyclic
