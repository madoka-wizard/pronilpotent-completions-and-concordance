module

public import Parafree.HmlBarGeneration
public import Parafree.HmlLatticeRational
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
public import Parafree.HmlTheoremC
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Restriction to the integers does not affect vanishing in positive degrees
-/

noncomputable section

namespace Parafree.Adic.Lattice

open CategoryTheory CategoryTheory.Limits Bar
open scoped Classical TensorProduct

variable {α G : Type} {p n : ℕ}

open groupHomology Finsupp Pro.Homology

variable {R : Type} [CommRing R] [Group G] (M : Rep.{0} R G)

/-- The original additive group and action, without the extra scalars. -/
def asInt : Rep.{0} ℤ G :=
  Rep.of (show Representation ℤ G M from
    { toFun := fun g => Coeff.overZ (M.ρ g).toAddMonoidHom
      map_one' := by
        apply LinearMap.ext
        intro x
        change M.ρ 1 x = x
        rw [map_one];rfl
      map_mul' := fun g h => by
        apply LinearMap.ext
        intro x
        change M.ρ (g*h) x = M.ρ g (M.ρ h x)
        rw [map_mul];rfl })

abbrev barD (n : ℕ) :
    ((Fin (n+1) → G) →₀ M) →+ ((Fin n → G) →₀ M) :=
  (inhomogeneousChains.d M n).hom.toAddMonoidHom

theorem barD_single (v : Fin (n+1) → G) (a : M) :
    barD M n (single v a) = single (Fin.tail v) (M.ρ (v 0)⁻¹ a) +
      ∑ i : Fin (n+1), (-1 : ℤ)^(i.val+1) • single (Fin.contractNth i (· * ·) v) a := by
  change inhomogeneousChains.d M n (single v a) = _
  rw [inhomogeneousChains.d_single]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ext w
  simp only [Finsupp.smul_apply]
  let _ : Module R M := M.hV2
  have h := Int.cast_smul_eq_zsmul R ((-1 : ℤ)^(i.val+1))
    ((single (Fin.contractNth i (· * ·) v) a) w)
  rw [Int.cast_pow,Int.cast_neg,Int.cast_one] at h
  exact h

theorem barD_int (x : (Fin (n+1) → G) →₀ M) :
    barD M n x = bd (asInt M) n x := by
  induction x using Finsupp.induction_linear with
  | zero => exact (map_zero (barD M n)).trans (map_zero (bd (asInt M) n)).symm
  | add x y hx hy =>
    rw [map_add,hx,hy]
    exact (map_add (bd (asInt M) n) x y).symm
  | single v a =>
    erw [barD_single,bd_eq,first_single,rem_single]
    rfl

theorem same_zero (n : ℕ) :
    IsZero (groupHomology M (n+1)) ↔ IsZero (groupHomology (asInt M) (n+1)) := by
  rw [vanishing_iff,vanishing_iff,inhomogeneousChains.d_def,inhomogeneousChains.d_def,
    inhomogeneousChains.d_def,inhomogeneousChains.d_def]
  change (∀ x, barD M n x = 0 → ∃ y, barD M (n+1) y = x) ↔
    (∀ x, bd (asInt M) n x = 0 → ∃ y, bd (asInt M) (n+1) y = x)
  simp only [barD_int M]
  rfl

theorem same_trivial (R G : Type) [CommRing R] [Group G] (n : ℕ) :
    IsZero (groupHomology (Rep.trivial R G R) (n+1)) ↔ IsZero (Hom G R (n+1)) :=
  same_zero _ _

end Parafree.Adic.Lattice

end

/-!
## Homology in the top degree of a free abelian group
-/

noncomputable section

namespace Parafree.Adic.Lattice

open CategoryTheory CategoryTheory.Limits Bar
open scoped Classical TensorProduct

variable {α G : Type} {p n : ℕ}

theorem top_nonzero [CommGroup G] {L : Type} [AddCommGroup L] [Nontrivial L]
    (e : Rank G n) : Nontrivial (Hom G L n) := by
  induction n generalizing G with
  | zero => exact (seed_bijective G L).1.nontrivial
  | succ n ih =>
    obtain ⟨χ,⟨s⟩,⟨w⟩⟩ := peel e
    let _ := ih w
    exact (join_bijective s L n).1.nontrivial

theorem top_nonzero_over [Group G] (R : Type) [CommRing R] [Nontrivial R]
    (e : G ≃* Multiplicative (Fin n → ℤ)) :
    ¬ IsZero (groupHomology (Rep.trivial R G R) n) := by
  let _ : CommGroup G :=
    { (inferInstance : Group G) with
      mul_comm := fun a b => e.injective (by rw [map_mul,map_mul,mul_comm]) }
  cases n with
  | zero =>
    intro h
    let f := groupHomology.H0IsoOfIsTrivial (Rep.trivial R G R)
    have hz := ModuleCat.subsingleton_of_isZero (h.of_iso f.symm)
    exact one_ne_zero (show (1 : R) = 0 from hz.elim 1 0)
  | succ n =>
    intro h
    have hh := ModuleCat.subsingleton_of_isZero ((same_trivial R G n).mp h)
    obtain ⟨x,y,hxy⟩ := top_nonzero (L := R) e
    exact hxy (hh.elim x y)

theorem induced_nonzero [Group G] {U : Subgroup G} (R : Type) [CommRing R] [Nontrivial R]
    (e : U ≃* Multiplicative (Fin n → ℤ)) :
    ¬ IsZero (groupHomology (Rep.ind U.subtype (Rep.trivial R U R)) n) :=
  fun h => top_nonzero_over R e (h.of_iso (groupHomology.indIso U (Rep.trivial R U R) n).symm)

end Parafree.Adic.Lattice

end

/-!
## Necessity of the finiteness hypothesis in Theorem C(i)
-/

noncomputable section

namespace Parafree.Adic.Lattice

open CategoryTheory CategoryTheory.Limits Bar
open scoped Classical TensorProduct

variable {α G : Type} {p n : ℕ}

theorem finite_over (hp : p.Prime) {R : Type} [CommRing R]
    (M : Rep.{0} R (Limit.Free α p)) [Finite M] (n : ℕ) (hn : 3 ≤ n) :
    IsZero (groupHomology M n) := by
  cases n with
  | zero => omega
  | succ n =>
    let _ : Finite (asInt M) := inferInstanceAs (Finite M)
    exact (same_zero M n).mpr (theoremCi hp _ _ hn)

theorem induced_example (hp : p.Prime) {x : Limit.Free α p} (hx : x ≠ 1) (n : ℕ) :
    ∃ U : Subgroup (Limit.Free α p), Nonempty (U ≃* Multiplicative (Fin n → ℤ)) ∧
      ¬ IsZero (groupHomology (Rep.ind U.subtype (Rep.trivial (ZMod p) U (ZMod p))) n) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨U,⟨e⟩⟩ := inside_free hx n
  exact ⟨U,⟨e⟩,induced_nonzero _ e⟩

theorem infinite_example (hp : p.Prime) [Nontrivial (Limit.Free α p)] (n : ℕ) (hn : 3 ≤ n) :
    ∃ M : Rep.{0} (ZMod p) (Limit.Free α p), Infinite M ∧ ¬ IsZero (groupHomology M n) := by
  obtain ⟨x,hx⟩ := exists_ne (1 : Limit.Free α p)
  obtain ⟨U,_,hu⟩ := induced_example hp hx n
  refine ⟨Rep.ind U.subtype (Rep.trivial (ZMod p) U (ZMod p)),⟨fun h => ?_⟩,hu⟩
  exact hu (finite_over hp _ n hn)

end Parafree.Adic.Lattice

end
