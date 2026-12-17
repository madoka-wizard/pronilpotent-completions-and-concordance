module

public import Parafree.HmlCup
import Lean.Elab.Tactic.Omega

/-!
# Countable fibres for every prime, and the lower bound in arbitrary rank
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology

open Family Lamp Surface
open scoped commutatorElement

universe u

theorem two_retract (α : Type u) [Nontrivial α] :
    ∃ (j : P Bool →* P α) (r : P α →* P Bool), Function.LeftInverse r j := by
  classical
  obtain ⟨x,y,hxy⟩ := exists_pair_ne α
  let f : Bool → α := fun b => if b then y else x
  let g : α → Bool := fun a => if a = x then false else true
  have he : Function.LeftInverse g f := by
    intro b
    cases b <;> simp [g,f,hxy.symm]
  let i := FreeGroup.lift (FreeGroup.of ∘ f)
  let l := FreeGroup.lift (FreeGroup.of ∘ g)
  have hl : l.comp i = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro b
    simp [l,i,he b]
  exact ⟨induced i,induced l,induced_leftInverse (fun a => DFunLike.congr_fun hl a)⟩

variable {G : Type u} [Group G] (j : P Bool →* G) (R : Type u) [CommRing R]

theorem pushed_relation (s : Bits) :
    ⁅j (letter false),j (pair s false)⁆ * ⁅j (letter true),j (pair s true)⁆ = 1 := by
  rw [← map_commutatorElement,← map_commutatorElement,← map_mul,relation,map_one]

def classes (s : Bits) : second R G := cls R (pushed_relation j s)

variable {j} {r : G →* P Bool}

theorem detect (hr : Function.LeftInverse r j) {k : Type} [Field k]
    [Module R (RatK k)] {s t : Bits} (h : ¬ exceptional k s t) :
    ∃ l : second R G →ₗ[R] RatK k, l (classes j R s) ≠ l (classes j R t) := by
  obtain ⟨c,hc,hne⟩ := separates h
  let c' : G → G → RatK k := fun x y => c (r x) (r y)
  have hc' : Closed c' := by
    intro x y z
    simpa only [c',map_mul] using hc (r x) (r y) (r z)
  obtain ⟨l,hl⟩ := integral_descends R hc'
  refine ⟨l,?_⟩
  rw [classes,classes,hl,hl]
  simpa only [eval,c',map_mul,map_commutatorElement,hr _] using hne

theorem prime_annihilates (p : ℕ) [Fact p.Prime] (x : RatK (ZMod p)) : p • x = 0 := by
  let h := (algebraMap (Polynomial (ZMod p)) (RatK (ZMod p))).comp (Polynomial.C)
  have hz : (p : RatK (ZMod p)) = 0 := by
    rw [← map_natCast h,CharP.cast_eq_zero (ZMod p) p,map_zero]
  rw [nsmul_eq_mul,hz,zero_mul]

theorem countable_fibres (hr : Function.LeftInverse r j) (p : ℕ) [Fact p.Prime]
    [Module R (RatK (ZMod p))] (t : Bits) :
    Set.Countable {s | ∃ w : second R G, classes j R s - classes j R t = p • w} := by
  refine (exceptional_countable (ZMod p) t).mono ?_
  rintro s ⟨w,hw⟩
  by_contra hn
  obtain ⟨l,hl⟩ := detect R hr (show ¬ exceptional (ZMod p) s t from hn)
  apply hl
  rw [← sub_eq_zero,← map_sub,hw,map_nsmul,prime_annihilates]

theorem all_primes (α : Type u) [Nontrivial α] :
    ∃ z : Bits → second (ULift.{u} ℤ) (P α), ∀ p : ℕ, p.Prime → ∀ t,
      Set.Countable {s | ∃ w, z s - z t = p • w} := by
  obtain ⟨j,_,hr⟩ := two_retract α
  refine ⟨classes j _,fun p hp t => ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  exact countable_fibres _ hr p t

theorem all_primes_int (α : Type) [Nontrivial α] :
    ∃ z : Bits → second ℤ (P α), ∀ p : ℕ, p.Prime → ∀ t,
      Set.Countable {s | ∃ w, z s - z t = p • w} := by
  obtain ⟨j,_,hr⟩ := two_retract α
  refine ⟨classes j _,fun p hp t => ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  exact countable_fibres _ hr p t

theorem cant_count : ¬ Set.Countable (Set.univ : Set Bits) := by
  classical
  intro hc
  have := Set.countable_univ_iff.mp hc
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat Bits
  let g : Set ℕ → Bits := fun s n => decide (n ∈ s)
  have hg : Function.Injective g := by
    intro s t he
    ext n
    simpa [g] using congrFun he n
  exact Function.cantor_injective _ (hf.comp hg)

theorem second_nontrivial (α : Type u) [Nontrivial α] :
    Nontrivial (second (ULift.{u} ℤ) (P α)) := by
  obtain ⟨z,hz⟩ := all_primes α
  by_contra! h
  apply cant_count
  apply (hz 2 Nat.prime_two (fun _ => false)).mono
  intro s _
  exact ⟨0,by rw [Subsingleton.elim (z s) (z (fun _ => false)),sub_self,smul_zero]⟩

end Parafree.Pro.Homology
