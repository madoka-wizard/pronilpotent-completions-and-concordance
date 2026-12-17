module

public import Parafree.HmlStandardTheoremF

/-!
# Free quotients of the component rank for arbitrary meridional groups
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised Orr

namespace CircleLink

variable {m : ℕ} {G : Type} [Group G] (j : FreeGroup (Fin m) →* G)
    (hj : Acyclic.Full j) (u : G →* FreeGroup (Fin m)) (hu : Function.Surjective u)

include hj hu in
theorem abelian_free :
    Function.Bijective (Abelianization.map u) ∧
    Function.Bijective (Abelianization.map (u.comp j)) := by
  have hs : Function.Surjective (Abelianization.map u) := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (commutator (FreeGroup (Fin m))) z
    obtain ⟨a,rfl⟩ := hu x
    exact ⟨Abelianization.of a,rfl⟩
  have hm : Function.Surjective (Abelianization.map j) := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (commutator G) z
    obtain ⟨a,ha⟩ := hj x
    exact ⟨Abelianization.of a,ha⟩
  have he : Abelianization.map (u.comp j) =
      (Abelianization.map u).comp (Abelianization.map j) := by
    apply MonoidHom.ext
    intro z
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (commutator (FreeGroup (Fin m))) z
    rfl
  have hb := Diagram.ab_hopfian (u.comp j) (by rw [he]; exact hs.comp hm)
  refine ⟨⟨?_,hs⟩,hb⟩
  intro x y h
  obtain ⟨a,rfl⟩ := hm x
  obtain ⟨b,rfl⟩ := hm y
  rw [he] at hb
  exact congrArg (Abelianization.map j) (hb.1 h)

include hj hu in
theorem full_section :
    ∃ t : FreeGroup (Fin m) →* G, (∀ a, u (t a) = a) ∧ Acyclic.Full t := by
  choose s hs using fun i => hu (FreeGroup.of i)
  let t := FreeGroup.lift s
  have h : u.comp t = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,show t (FreeGroup.of i) = s i from FreeGroup.lift_apply_of]
    exact hs i
  have he (a) : u (t a) = a := DFunLike.congr_fun h a
  refine ⟨t,he,fun x => ⟨u x,(abelian_free j hj u hu).1.1 ?_⟩⟩
  exact congrArg Abelianization.of (he (u x))

end CircleLink

end Parafree.Pro.Homology.Transport

end

