module

public import Parafree.HmlLoops
import Lean.Elab.Tactic.Omega

/-!
# A normalized Shapiro equivalence and its inverse on cycles
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cosets

open CategoryTheory groupHomology Wreath Finsupp Surface
open scoped MonoidAlgebra

variable {G : Type} [Group G] (U : Subgroup G) [U.Normal] (R : Type) [CommRing R]

def delta : Surface.trivial R U ⟶ Rep.res U.subtype (space R (projQ U)) :=
  Rep.ofHom ⟨LinearMap.toSpanSingleton R R[G ⧸ U] (MonoidAlgebra.single 1 1),by
    intro g
    apply LinearMap.ext
    intro r
    have hg : projQ U g.val = 1 := (QuotientGroup.eq_one_iff _).mpr g.property
    change r • (MonoidAlgebra.single 1 1 : R[G ⧸ U]) =
      (Cover.regular R _).ρ (projQ U g.val) (r • (MonoidAlgebra.single 1 1 : R[G ⧸ U]))
    rw [hg,map_one,Module.End.one_apply]⟩

theorem delta_apply (r : R) : (delta U R).hom r = MonoidAlgebra.single 1 r := by
  change r • (MonoidAlgebra.single 1 1 : R[G ⧸ U]) = _
  rw [MonoidAlgebra.smul_single',mul_one]

abbrev incChain := chainsMap₂ (B := space R (projQ U)) U.subtype (delta U R)
abbrev incCycle := mapCycles₂ (B := space R (projQ U)) U.subtype (delta U R)
abbrev inc := groupHomology.map (B := space R (projQ U)) U.subtype (delta U R) 2

theorem inc_single (u v : U) (r : R) :
    incChain U R (single (u,v) r) = atom (u.val,v.val) 1 r := by
  rw [incChain,map_chain₂,delta_apply]
  rfl

theorem inc_pi (x : cycles₂ (Surface.trivial R U)) :
    inc U R (H2π _ x) = H2π _ (incCycle U R x) :=
  map_pi₂ _ _ _

variable {U R} (s : Transversal U)

theorem project_inc (x : U × U →₀ R) : project₂ s R (incChain U R x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a r =>
    obtain ⟨u,v⟩ := a
    rw [inc_single,project₂_atom,dest_sub,s.loop_subgroup,s.loop_subgroup]

theorem inc_project (x : G × G →₀ R[G ⧸ U]) :
    incChain U R (project₂ s R x) = move (projQ U) s.rep R x := by
  induction x using Cosets.induction with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | point a q r =>
    obtain ⟨g,h⟩ := a
    rw [project₂_atom,inc_single,move_atom,
      show dest (projQ U) (s.rep q) q = 1 from
        by rw [dest,projQ,s.proj,inv_mul_cancel]]
    rfl

theorem inc_projected (x : cycles₂ (space R (projQ U))) :
    inc U R (H2π _ (projected s x)) = H2π _ x := by
  rw [inc_pi,H2π_eq_iff]
  change incChain U R (project₂ s R x.val) - x.val ∈ _
  rw [inc_project]
  exact prism_cycle _ _ x

theorem inc_bijective (U : Subgroup G) [U.Normal] (R : Type) [CommRing R] :
    Function.Bijective (inc U R) := by
  let t := Transversal.choose U
  constructor
  · intro a b
    induction a using H2_induction_on with
    | h x =>
      induction b using H2_induction_on with
      | h y =>
        intro h
        rw [inc_pi,inc_pi,H2π_eq_iff] at h
        have h' := projects_boundary t h
        change project₂ t R (incChain U R x.val - incChain U R y.val) ∈ _ at h'
        rw [map_sub,project_inc,project_inc] at h'
        exact (H2π_eq_iff x y).mpr h'
  · intro a
    induction a using H2_induction_on with
    | h x => exact ⟨_,inc_projected t x⟩

def shapiro (U : Subgroup G) [U.Normal] (R : Type) [CommRing R] :
    second R U ≃ₗ[R] H2 (space R (projQ U)) :=
  LinearEquiv.ofBijective (inc U R).hom (inc_bijective U R)

theorem shapiro_symm (x : cycles₂ (space R (projQ U))) :
    (shapiro U R).symm (H2π _ x) = H2π _ (projected s x) :=
  (shapiro U R).symm_apply_eq.mpr (inc_projected s x).symm

end Parafree.Pro.Homology.Cosets
