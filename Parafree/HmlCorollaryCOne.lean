module

public import Parafree.HmlWedgeFormula
public import Parafree.HmlTheoremC
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The sum of the integral homology isomorphisms on the centralizers
-/

noncomputable section

namespace Parafree.Adic

open CategoryTheory CategoryTheory.Limits Delta Bar
open scoped Classical

variable {α : Type} {p : ℕ}

variable {G I : Type} [Group G]

/-- The exterior power is taken on the abelian group underlying the subgroup. -/
abbrev exteriorAt (A : Large G) (n : ℕ) : ModuleCat ℤ :=
  let _ := abelianStructure A.val.maximal
  ModuleCat.of ℤ (Bar.Exterior A.val.group n)

abbrev ExteriorSum (s : Reps G (Large G) I) (n : ℕ) :=
  Direct (fun i => exteriorAt (s.point i) n)

def exteriorSumIso (ht : NoFiniteSubgroups G) (s : Reps G (Large G) I) (n : ℕ) :
    Direct (family (groups s) (Tr G ℤ) n) ≃+ ExteriorSum s n :=
  DFinsupp.mapRange.addEquiv (β₁ := fun i => ↥(family (groups s) (Tr G ℤ) n i))
    (β₂ := fun i => ↥(exteriorAt (s.point i) n)) (fun i =>
      let _ := abelianStructure (s.point i).val.maximal
      (integralIso (ht.of_injective _ (groups s i).subtype_injective) n).toAddEquiv)

def sumMap (ht : NoFiniteSubgroups G) (s : Reps G (Large G) I) (n : ℕ) :
    ExteriorSum s n →+ Hom G ℤ n :=
  (inclusions (groups s) (Tr G ℤ) n).comp (exteriorSumIso ht s n).symm.toAddMonoidHom

theorem sumMap_bijective (ht : NoFiniteSubgroups G) {e : G →* Limit.Free α p}
    (hp : p.Prime) (he : Function.Injective e) (s : Reps G (Large G) I) (n : ℕ) (hn : 3 ≤ n) :
    Function.Bijective (sumMap ht s n) := by
  have hh := Delta.arbitrary hp he s (Tr G ℤ) n (by omega)
  have hi : Function.Bijective (inclusions (groups s) (Tr G ℤ) n) := ⟨hh.1,hh.2 hn⟩
  exact hi.comp (exteriorSumIso ht s n).symm.bijective

def sumIso (ht : NoFiniteSubgroups G) {e : G →* Limit.Free α p}
    (hp : p.Prime) (he : Function.Injective e) (s : Reps G (Large G) I) (n : ℕ) (hn : 3 ≤ n) :
    Hom G ℤ n ≃+ ExteriorSum s n :=
  (AddEquiv.ofBijective _ (sumMap_bijective ht hp he s n hn)).symm

end Parafree.Adic

end

/-!
## Corollary C.1 with the exterior powers indexed by conjugacy classes
-/

noncomputable section

namespace Parafree.Adic

open CategoryTheory CategoryTheory.Limits Delta Bar
open scoped Classical

variable {α : Type} {p : ℕ}

/-- The isomorphism works with every transversal of the noncyclic maximal abelian subgroups. -/
def corollaryCIso (hp : p.Prime) {I : Type}
    (s : Reps (Limit.Free α p) (Large (Limit.Free α p)) I) (n : ℕ) (hn : 3 ≤ n) :
    Hom (Limit.Free α p) ℤ n ≃+ ExteriorSum s n :=
  sumIso (rigid (e := MonoidHom.id _) Function.injective_id hp).tf
    (e := MonoidHom.id _) hp Function.injective_id s n hn

theorem corollaryC1 (α : Type) (hp : p.Prime) :
    IsAddTorsionFree (Hom (Limit.Free α p) ℤ 2) ∧
      ∀ n : ℕ, 3 ≤ n →
        Nonempty (Hom (Limit.Free α p) ℤ n ≃+ ExteriorSum (Delta.reps (Limit.Free α p)) n) ∧
        ∀ d : ℕ, d ≠ 0 → Function.Bijective (fun x : Hom (Limit.Free α p) ℤ n => d • x) :=
  ⟨h2_tf hp α,fun n hn => ⟨⟨corollaryCIso hp _ n hn⟩,uniquely_divisible hp α n hn⟩⟩

/-- In degree two a finite module also has zero source in the sum map for the whole group. -/
theorem finite_source_zero (hp : p.Prime) {I : Type}
    (s : Reps (Limit.Free α p) (Large (Limit.Free α p)) I)
    (M : Rep.{0} ℤ (Limit.Free α p)) [Finite M] (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (Direct (family (groups s) M n)) := by
  constructor
  intro x y
  apply DFinsupp.ext
  intro i
  let C := (s.point i).val
  let _ : Finite (Rep.res C.group.subtype M) := inferInstanceAs (Finite M)
  exact (ModuleCat.subsingleton_of_isZero
    (centralizer_vanish hp C.maximal C.nonzero (Rep.res C.group.subtype M) n hn)).elim _ _

end Parafree.Adic

end
