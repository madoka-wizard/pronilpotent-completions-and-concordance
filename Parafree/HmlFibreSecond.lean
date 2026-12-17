module

public import Parafree.HmlFibreResidual
public import Parafree.HmlTheoremD
public import Parafree.HmlFibreCocycle
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Commutation of the two axes in a central extension
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

open scoped commutatorElement

variable {V : Type} [Group V] {π : V →* H}

theorem mutually_prime {x y : V} (hx : x^3 = 1) (hy : y^5 = 1)
    (h : ⁅x,y⁆ ∈ Subgroup.center V) : Commute x y := by
  apply commutatorElement_eq_one_iff_commute.mp
  apply coprime
  · have hc : Commute x ⁅x,y⁆ := Subgroup.mem_center_iff.mp h x
    rw [← Nil.comm_pow hc,hx,commutatorElement_one_left]
  have h' : ⁅y,x⁆ ∈ Subgroup.center V := by
    rw [← commutatorElement_inv]
    exact (Subgroup.center V).inv_mem h
  have hc : Commute y ⁅y,x⁆ := Subgroup.mem_center_iff.mp h' y
  have he : ⁅y,x⁆^5 = 1 := by rw [← Nil.comm_pow hc,hy,commutatorElement_one_left]
  rw [← commutatorElement_inv,inv_pow,he,inv_one]

theorem commute_pair {q : ℕ} [NeZero q] (f : X q →* V) (x : V)
    (h : ∀ i, Commute x (f (basis q i))) (y : X q) : Commute x (f y) := by
  have he : (MulAut.conj x).toMonoidHom.comp f = f := by
    apply ext
    intro i
    change x * f (basis q i) * x⁻¹ = _
    rw [(h i).eq,mul_inv_cancel_right]
  exact mul_inv_eq_iff_eq_mul.mp (show x * f y * x⁻¹ = f y from DFunLike.congr_fun he y)

theorem commute_lifts (hc : π.ker ≤ Subgroup.center V)
    {l : X 3 →* V} {r : X 5 →* V} (hl : π.comp l = MonoidHom.inl _ _)
    (hr : π.comp r = MonoidHom.inr _ _) (x : X 3) (y : X 5) : Commute (l x) (r y) := by
  refine commute_pair r (l x) (fun j => (commute_pair l (r (basis 5 j)) ?_ x).symm) y
  intro i
  apply Commute.symm
  apply mutually_prime
  · rw [← map_pow,basis_pow,map_one]
  · rw [← map_pow,basis_pow,map_one]
  apply hc
  rw [MonoidHom.mem_ker,map_commutatorElement,← MonoidHom.comp_apply π l,
    ← MonoidHom.comp_apply π r,hl,hr,commutatorElement_eq_one_iff_mul_comm]
  change (basis 3 i, (1 : X 5)) * (1,basis 5 j) = (1,basis 5 j) * (basis 3 i,1)
  simp

theorem section_of_pairs (hc : π.ker ≤ Subgroup.center V)
    {l : X 3 →* V} {r : X 5 →* V} (hl : π.comp l = MonoidHom.inl _ _)
    (hr : π.comp r = MonoidHom.inr _ _) : ∃ f : H →* V, ∀ b, π (f b) = b := by
  let f : H →* V := MonoidHom.mk' (fun b => l b.1 * r b.2) (by
    intro a b
    rw [Prod.fst_mul,Prod.snd_mul,map_mul,map_mul,mul_assoc,← mul_assoc (l b.1),
      (commute_lifts hc hl hr _ _).eq,mul_assoc,mul_assoc])
  refine ⟨f,fun b => ?_⟩
  change π (l b.1 * r b.2) = b
  rw [map_mul,← MonoidHom.comp_apply π l,← MonoidHom.comp_apply π r,hl,hr]
  change (b.1,1) * (1,b.2) = b
  simp

end Parafree.Pro.Homology.Revised.Fibre

end

/-!
## The product in Remark 7.2 has trivial second integral homology
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

theorem H_h2 : Subsingleton (Surface.second ℤ H) := by
  let hc := Central.quotient_closed H
  let j := Adjoin.j (Central.Quot H) 15
  have h₃ := Adjoin.root_of_dvd (Central.Quot H) 15 (by decide : 3 ∣ 15)
  have h₅ := Adjoin.root_of_dvd (Central.Quot H) 15 (by decide : 5 ∣ 15)
  obtain ⟨a,ha⟩ := Twist.lift_pair hc j h₃ (MonoidHom.inl (X 3) (X 5))
  obtain ⟨b,hb⟩ := Twist.lift_pair hc j h₅ (MonoidHom.inr (X 3) (X 5))
  obtain ⟨f,hf⟩ := section_of_pairs (Twist.central (Twist.change_closed hc j)) ha hb
  exact vanishes j (Adjoin.injective _ _ (by decide)) (Twist.primitive _ f hf)

open CategoryTheory CategoryTheory.Limits

theorem H2_epi : Epi (Orr.inducedH G.subtype 2) := by
  let _ := H_h2
  exact (ModuleCat.epi_iff_surjective _).mpr fun x => ⟨0,Subsingleton.elim _ _⟩

end Parafree.Pro.Homology.Revised.Fibre

end
