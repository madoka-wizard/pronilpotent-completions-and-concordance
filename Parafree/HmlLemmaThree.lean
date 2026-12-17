module

public import Parafree.HmlRelativeBound
public import Parafree.HmlPresentationTor
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Relative augmentation modules and derivative closures, Lemmas 3.1 and 3.2
-/

noncomputable section

namespace Parafree.Pro.Derivative

universe u v w

open Fractions Relative Submodule
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G}


theorem lemma31_first {T : Tower G} {S : System T M} {m : ℕ} (L : Window S m)
    {Y : Type} [AddCommGroup Y] [Module (GroupRing G p) Y]
    (hy : Module.Projective (GroupRing L.W.char.ker p)
      (Res (ZMod p) (kernelInclusion L.W.char) Y)) :
    DScalar.FirstVanishes M.ρ Y :=
  DScalar.first_vanishes fun f hf => Average.window_onto L f hf hy

theorem lemma32 [Group.FG G] (h : Compatible e M) (H : Subgroup G) :
    let L := dClosure M.act H
    (∀ x, x ∈ L ↔ d M x ∈ W M H) ∧ L.FG ∧
    Function.Injective (toTop M L) ∧ LinearMap.range (toTop M L) = W M H ∧
    DScalar.FirstVanishes M.ρ (ideal (ZMod p) (⊤ : Subgroup G)) :=
  ⟨closure_iff M H,closure_finite h H,closure_injective h H,closure_image M H,
    DScalar.first_vanishes (fun f hf => ideal_onto h f hf)⟩

end Parafree.Pro.Derivative

end

/-!
## Proposition 3.3, both vanishings in (8)
-/

noncomputable section

namespace Parafree.Pro.Derivative

universe u v w

open Fractions Relative Submodule
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G}


def induce (k : Type v) [CommRing k] (A : Subgroup G) :
    ideal k A →ₗ[k[G]] ideal k (⊤ : Subgroup G) := inclusion (ideal_le k le_top)

theorem ideal_exact (k : Type v) [CommRing k] (A : Subgroup G) :
    Function.Exact (induce k A) (ontoRel k A ⊤) := by
  intro y
  rw [ontoRel_zero]
  exact ⟨fun hy => ⟨⟨y.val,hy⟩,Subtype.ext rfl⟩,by rintro ⟨x,rfl⟩;exact x.property⟩

theorem formula8 [Group.FG G] (h : Compatible e M) (hi : Function.Bijective (toTop M A)) :
    Subsingleton (DScalar.Space M.ρ (Pro.Rel (ZMod p) A)) ∧
    DScalar.FirstVanishes M.ρ (Pro.Rel (ZMod p) A) := by
  have he := ideal_exact (ZMod p) A
  have hs := ontoRel_surj (ZMod p) A (⊤ : Subgroup G)
  have heq : Function.Bijective (DScalar.map M.ρ (induce (ZMod p) A)) := hi
  refine ⟨DScalar.quotient_zero heq.2 he hs,DScalar.first_vanishes ?_⟩
  have ht : DScalar.FirstVanishes M.ρ (ideal (ZMod p) (⊤ : Subgroup G)) :=
    (lemma32 h A).2.2.2.2
  intro B _ _ q hq
  exact DScalar.quotient_onto ht heq.1 he hs q hq

theorem relative_iso [Group.FG G] (h : Compatible e M) (hi : Function.Bijective (toTop M A))
    {X : Type} [AddCommGroup X] [Module (GroupRing G p) X]
    (q : X →ₗ[GroupRing G p] Pro.Rel (ZMod p) A) (hq : Function.Surjective q) :
    DualIso M.ρ q.ker := by
  obtain ⟨hz,ht⟩ := formula8 h hi
  exact ⟨DScalar.onto_of_first ht q hq,DScalar.dense_of_zero hz q hq⟩

end Parafree.Pro.Derivative

end
