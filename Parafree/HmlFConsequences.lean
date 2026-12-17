module

public import Parafree.HmlTheoremF
public import Parafree.HmlSphereLifts
public import Parafree.HmlFibreCocycle
public import Parafree.HmlLevineSurgery

/-!
# The three inputs to the geometric arguments of Theorem F

The statements below are about diagrams, reduced simplicial models, and
group maps. In particular a map of groups alone does not build embedded
annuli or balls. The conditional statements make this distinction explicit.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology

open Revised Orr CategoryTheory CategoryTheory.Limits

namespace Orr.Diagram

variable {m : ℕ} (D : Diagram (Fin m))

/-- The group map out of zero surgery and the degree-three obstruction. -/
def LevineData : Prop :=
  ∃ z : D.presentation.Filling →* Vogel.Alg (Fin m),
    z.comp (D.presentation.fill.comp D.presentation.m) =
      canonical .algebraic (FreeGroup (Fin m)) ∧ inducedH z 3 = 0

theorem theoremF_i_algebra :
    (D.presentation.Vanishing ↔ D.LevineData) ∧
    (D.presentation.Vanishing ↔ D.BoundaryComparison) ∧
    (D.decideMilnor = true ↔ D.presentation.Vanishing) ∧
    (∀ h : D.presentation.Vanishing, D.presentation.universalClass h = 0) ∧
    ∀ (h : D.presentation.Vanishing)
      (E : Based D.presentation.m D.presentation.longitude) (z : E.filled.Positive 1),
        D.presentation.theta h E z = 0 :=
  ⟨D.presentation.criterion (corollaryE1_groups (Fin m) .algebraic).1,
   D.boundary_iff,D.decideMilnor_spec,D.universal_orr,D.orr_vanishes⟩

/-- P must be instantiated by geometric concordance to the specified
kind of sublink. The two bridges to the geometric setting are explicit. -/
theorem theoremF_i_of_geometry {P : Prop} (levine : D.LevineData → P)
    (exterior : P → D.BoundaryComparison) :
    (D.presentation.Vanishing ↔ P) ∧ (D.decideMilnor = true ↔ P) ∧
    (P → ∃ h : D.presentation.Vanishing, D.presentation.universalClass h = 0) := by
  have e : D.presentation.Vanishing ↔ P :=
    ⟨levine ∘ D.theoremF_i_algebra.1.mp,of_boundary_comparison ∘ exterior⟩
  exact ⟨e,D.decideMilnor_spec.trans e,fun h => ⟨e.mpr h,D.universal_orr _⟩⟩

end Orr.Diagram

namespace Revised.SphereFilling

open Kan Kan.Cells Kan.Edge

variable {X S : Shape} {m : ℕ} (T : Attaching (Fin m) S X) (v : S.obj 0)
  [Subsingleton (S.obj 1)]

/-- Data on the quotient required in §9.4. -/
def CochranData {G : Type} [Group G] (s : Fin m → G) : Prop :=
  Function.Surjective (reduceGroup G) ∧ (reduceGroup G).ker = residual G ∧
  Group.IsFinitelyPresented (red G) ∧ Stallings.Minimal ((reduceGroup G) ∘ s) ∧
  IsZero (Surface.second ℤ (red G)) ∧
  IsZero (groupHomology (Orr.trivial (red G)) 4) ∧
  IsZero (groupHomology (Rep.trivial ℤ (red G) (ZMod 2)) 3) ∧
  IsZero (groupHomology (Surface.trivial (ZMod 2) (red G)) 3)

/-- No homology condition on the *exterior group* is an input here.
The homotopy and homology hypotheses are on the filled space. -/
theorem theoremF_ii_algebra (hx : Vogel.FiniteType X)
    (hπ : Connected T.space.Loops) (h₂ : Subsingleton (T.space.ReducedH 2)) :
    Subgroup.normalClosure (Set.range (mer T v)) = ⊤ ∧
    IsIso (inducedH (μ T v) 1) ∧ IsZero (Surface.second ℤ (Fundamental X)) ∧
    Stages (μ T v) ∧ CochranData (mer T v) := by
  have := hx.fg
  have hs := stages T v hx.1 hπ h₂
  have h₁ := hs.first_iso
  have hz : IsZero (Surface.second ℤ (Fundamental X)) :=
    ModuleCat.isZero_iff_subsingleton.mpr (Fibre.superperfect (lifts T hx.1 hπ h₂ v))
  have hn := normal T v hπ
  have he : μ T v ∘ FreeGroup.of = mer T v := funext (mu_of T v)
  have ha := Stallings.cochran h₁ hz (by rw [he]; exact hn)
  rw [he] at ha
  exact ⟨hn,h₁,hz,ha⟩


section Exterior

variable {G B U V : Type} [Group G] [Group B] [Group U] [Group V]

/-- The circle surgeries identify the first bordism group U with the
specified quotient relative to the boundary. The second surgery and
passage to the exterior are represented by the two isomorphisms below.
In particular, the resulting map has the specified kernel, independently
of any abstract isomorphism between the source and the target. -/
theorem exterior_map (j : G →* B) (boundary : G →* U)
    (circleSurgery : U ≃* red G) (sphereSurgery : U ≃* V) (collar : V ≃* B)
    (hrel : ∀ x, circleSurgery (boundary x) = reduceGroup G x)
    (hinc : ∀ x, j x = collar (sphereSurgery (boundary x))) :
    (∃ e : B ≃* red G, e.toMonoidHom.comp j = reduceGroup G) ∧
      Function.Surjective j ∧ j.ker = residual G ∧ Stages j := by
  let e := (collar.symm.trans sphereSurgery.symm).trans circleSurgery
  have he (x) : e (j x) = reduceGroup G x := by
    rw [hinc]
    change circleSurgery (sphereSurgery.symm (collar.symm (collar _))) = _
    rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply,hrel]
  have ho : Function.Surjective j := by
    intro y
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (residual G) (e y)
    exact ⟨x,e.injective ((he x).trans hx)⟩
  have hk : j.ker = residual G := by
    ext x
    rw [MonoidHom.mem_ker,← e.injective.eq_iff,he,map_one]
    exact QuotientGroup.eq_one_iff _
  exact ⟨⟨e,MonoidHom.ext he⟩,ho,hk,stages_of_epimorphism ho hk.le⟩

end Exterior

end Revised.SphereFilling

namespace Revised.Vogel

open Kan

/-- Every localization in the simplicial model has trivial higher
homotopy groups. The entry map supplies an actual such model. -/
theorem theoremF_iii_aspherical (m : ℕ) :
    Localization (entry (Fin m)) ∧
    ∀ {W : Shape} {a : (Bouquet.rose (Fin m)).Map W}, Localization a →
      ∀ n : ℕ, Subsingleton (W.Homotopy (n+1)) :=
  ⟨(explicit_model (Fin m)).1,fun h => h.equivalence.2.1.2⟩

end Revised.Vogel
end Parafree.Pro.Homology

end
