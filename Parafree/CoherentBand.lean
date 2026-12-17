module

public import Parafree.DiagramInduction
import Lean.Elab.Tactic.Omega

/-!
# Extending a conjugacy rule over arbitrarily many positive translates
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

variable {α : G ≃* G} {Y B : Finset G}

variable {D₀ : Subgroup G} {n : ℕ}

variable {f g : G → D} {a d : D} {m : ℕ}

def band (α : G ≃* G) (U : Subgroup G) : ℕ → Subgroup G
  | 0 => U
  | n+1 => step α (band α U n)

theorem band_mono (α : G ≃* G) (U : Subgroup G) : Monotone (band α U) :=
  monotone_nat_of_le_succ (fun _ => le_step)

theorem band_initial : U ≤ band α U n := (band_mono α U) (Nat.zero_le n)

theorem band_fg (hu : U.FG) (α : G ≃* G) (n : ℕ) : (band α U n).FG := by
  induction n with
  | zero => exact hu
  | succ n ih => exact step_fg α ih

structure Compatible (α : G ≃* G) (U : Subgroup G) (f : G → D) (a : D)
    (n : ℕ) (g : G → D) : Prop where
  law : Law (band α U (n+1)) g
  base : ∀ x ∈ U, g x = f x
  shift : ∀ x ∈ band α U n, g (α x) = a * g x * a⁻¹

theorem conjugate_law (hf : Law U f) (a : D) : Law U (fun x => a * f x * a⁻¹) := by
  intro x hx y hy
  simp only [hf x hx y hy,mul_assoc,inv_mul_cancel_left]

theorem shift_law (hf : Law (step α U) f) : Law U (fun x => f (α x)) := by
  intro x hx y hy
  change f (α (x*y)) = _
  rw [map_mul,hf _ (step_in α hx) _ (step_in α hy)]

variable {D' : Type u} [Group D'] {f' g' : G → D'} {a' : D'}

theorem Compatible.lift (hk : Compatible α U f' a' n g')
    (hy : Generates (band α U n) (band α U (n+1)) Y)
    (he : Extends (band α U (n+1)) (band α U (n+2)) (α '' (Y : Set G))) :
    ∃ k, Compatible α U f' a' (n+1) k := by
  let z (x : G) := a' * g' (α.symm x) * a'⁻¹
  obtain ⟨k,hl,hk',hz⟩ := he D' g' z hk.law
  refine ⟨k,hl,fun t ht => (hk' _ (band_initial ht)).trans (hk.base _ ht),?_⟩
  apply hy.eq_law (shift_law hl) (conjugate_law (hl.restrict le_step) a')
  · intro x hx
    rw [hk' _ (step_in α hx),hk' _ (le_step hx),hk.shift _ hx]
  intro y h
  rw [hz _ ⟨y,h,rfl⟩,hk' _ (hy.mem h)]
  simp [z]

theorem compatible_all [IsFreeGroup G] (hr : ResiduallyP G 2)
    (hu : U.FG) (hd : D₀ ≤ U) (hy : Generates U (step α U) Y)
    (hm : Optimum α D₀ Y.card)
    (hf : Law (step α U) f') (ha : ∀ x ∈ U, f' (α x) = a' * f' x * a'⁻¹) (n : ℕ) :
    ∃ (B : Finset G) (g : G → D'), B.card = Y.card ∧
      Generates (band α U n) (band α U (n+1)) B ∧ Compatible α U f' a' n g := by
  classical
  induction n with
  | zero => exact ⟨Y,f',rfl,hy,hf,fun _ _ => rfl,ha⟩
  | succ n ih =>
    obtain ⟨B,g,hc,hB,hg⟩ := ih
    let C := B.image α
    have hc' : C.card = Y.card :=
      (Finset.card_image_of_injective B α.injective).trans hc
    have hC : Generates (band α U (n+1)) (band α U (n+2)) C := by
      rw [show (C : Set G) = α '' (B : Set G) from Finset.coe_image]
      exact shifted_generates hB
    have he := Diagram.relative_freeness hr (band_fg hu α (n+1))
      (hd.trans band_initial) hC (hc'.symm ▸ hm)
    rw [show (C : Set G) = α '' (B : Set G) from Finset.coe_image] at he
    obtain ⟨k,hk⟩ := hg.lift hB he
    exact ⟨C,k,hc',hC,hk⟩

end Parafree.Coherence
