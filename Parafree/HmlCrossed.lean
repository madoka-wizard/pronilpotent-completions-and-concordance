module

public import Parafree.ProCharacters
public import Parafree.HmlUpper
public import Mathlib.Algebra.Module.ZMod
import Lean.Elab.Tactic.Omega

/-!
# Detecting crossed maps on the original letters using finite wreath products
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cover

open Finsupp

variable {α Q : Type} [Group Q] {p : ℕ} [Fact p.Prime]

def gen (i : α) : P α := unit (FreeGroup α) (FreeGroup.of i)

theorem by_generators {G D : Type} [Group G] [Group D] [Group.FG G] [Group.IsNilpotent D]
    (f g : Completion G →* D) (h : f.comp (unit G) = g.comp (unit G)) : f = g := by
  obtain ⟨n,hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp
    (inferInstance : Group.IsNilpotent D)
  have finiteLevel (u : Completion G →* D) : FiniteLevel u :=
    ⟨n,by rw [fg_proj_ker]; exact lowerCentral_le_ker _ hn⟩
  exact (finiteLevel f).ext (finiteLevel g) fun x => DFunLike.congr_fun h x

theorem on_letters [Finite α] [Group.IsNilpotent Q] {f g : P α →* Q}
    (h : ∀ i, f (gen i) = g (gen i)) : f = g :=
  by_generators _ _ (FreeGroup.ext_hom _ _ h)

variable {R : Type} [CommRing R] (π : P α →* Q) (M : Rep.{0} R Q)

def Crossed {G : Type} [Group G] (π : G →* Q) (M : Rep.{0} R Q) {A : Type} [AddCommGroup A] (w : (G →₀ M) →+ A) : Prop :=
  ∀ g h : G, ∀ m : M,
    w (single (g*h) m) = w (single g m) + w (single h (M.ρ (π g)⁻¹ m))

def ZeroOnLetters {A : Type} [AddCommGroup A] (w : (P α →₀ M) →+ A) : Prop :=
  ∀ i m, w (single (gen i) m) = 0

def test {w : (P α →₀ M) →+ ZMod p} (hw : Crossed π M w) (m : M) :
    P α →* Multiplicative (ZMod p) ≀ᵣ Q :=
  MonoidHom.mk' (fun g => ⟨fun a => Multiplicative.ofAdd (w (single g (M.ρ a m))),π g⟩)
    (fun g h => RegularWreathProduct.ext (by
      funext a
      change Multiplicative.ofAdd (w (single (g*h) (M.ρ a m))) =
        Multiplicative.ofAdd (w (single g (M.ρ a m)) +
          w (single h (M.ρ ((π g)⁻¹ * a) m)))
      rw [hw,map_mul,Module.End.mul_apply]) (map_mul π g h))

variable [Finite α] [Finite Q]

theorem test_zero (hp : IsPGroup p Q) {w : (P α →₀ M) →+ ZMod p}
    (hw : Crossed π M w) (hz : ZeroOnLetters M w) (x : P α →₀ M) : w x = 0 := by
  have hc : IsPGroup p (Multiplicative (ZMod p)) := by
    exact IsPGroup.of_card (n := 1) ((Nat.card_congr Multiplicative.toAdd).trans
      ((Nat.card_zmod p).trans (pow_one p).symm))
  let _ := (Wreath.isPGroup hc hp).isNilpotent
  induction x using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add,hx,hy,zero_add]
  | single g m =>
    have he : test π M hw m =
        (RegularWreathProduct.inl : Q →* Multiplicative (ZMod p) ≀ᵣ Q).comp π :=
      on_letters fun i => RegularWreathProduct.ext
        (funext fun a => congrArg Multiplicative.ofAdd (hz i (M.ρ a m))) rfl
    have hu : w (single g (M.ρ 1 m)) = 0 :=
      congrArg (fun z : Multiplicative (ZMod p) ≀ᵣ Q => (z.left 1).toAdd)
        (DFunLike.congr_fun he g)
    simpa only [map_one,Module.End.one_apply] using hu

variable {A : Type} [AddCommGroup A]

omit [Finite α] [Finite Q] in
theorem Crossed.post {w : (P α →₀ M) →+ A} (hw : Crossed π M w) {B : Type} [AddCommGroup B]
    (f : A →+ B) : Crossed π M (f.comp w) := by
  intro g h m
  rw [AddMonoidHom.comp_apply,hw,map_add]
  rfl

theorem separate_point {V : Type} [AddCommGroup V] [Module (ZMod p) V] {v : V} (hv : v ≠ 0) :
    ∃ f : V →ₗ[ZMod p] ZMod p, f v ≠ 0 := by
  obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem
    (show v ∉ (⊥ : Submodule (ZMod p) V) from fun he => hv ((Submodule.mem_bot _).mp he))
  exact ⟨f,hf⟩

theorem unique_crossed (hp : IsPGroup p Q) (e : ℕ) (w : (P α →₀ M) →+ A)
    (hw : Crossed π M w) (hz : ZeroOnLetters M w) (he : ∀ x, p^e • w x = 0) :
    ∀ x, w x = 0 := by
  induction e generalizing w with
  | zero => simpa only [pow_zero,one_smul] using he
  | succ e ih =>
    let f : A →+ A := p • AddMonoidHom.id A
    have h : ∀ x, p • w x = 0 := ih (f.comp w) (hw.post π M f)
      (fun i m => by rw [AddMonoidHom.comp_apply,hz,map_zero]) (fun x => by
        change p^e • p • w x = 0
        rw [← mul_smul,← pow_succ,he])
    let _ : Module (ZMod p) w.range := AddCommGroup.zmodModule fun y => by
      obtain ⟨x,hx⟩ := y.property
      exact Subtype.ext (show p • y.val = 0 by rw [← hx,h])
    let t := w.rangeRestrict
    have ht : Crossed π M t := by
      intro g h m
      exact Subtype.ext (hw g h m)
    have htz : ZeroOnLetters M t := fun i m => Subtype.ext (hz i m)
    intro x
    by_contra hn
    obtain ⟨l,hl⟩ := separate_point (p := p) (V := w.range) (v := t x)
      (fun he => hn (congrArg Subtype.val he))
    exact hl (test_zero π M hp (ht.post π M l.toAddMonoidHom)
      (fun i m => by rw [AddMonoidHom.comp_apply,htz,map_zero]) x)

end Parafree.Pro.Homology.Cover
