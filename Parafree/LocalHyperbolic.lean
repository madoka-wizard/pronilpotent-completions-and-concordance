module

public import Parafree.LinearFilling
public import Parafree.CyclicIndex
public import Parafree.Statements
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Consequence C from D, and descent of D through finite index
-/

@[expose] public section

namespace Parafree

universe u

variable {G : Type u} [Group G]

theorem LocallyHyperbolic.coherent (h : LocallyHyperbolic G) : Coherent G :=
  fun L hL => (h L hL).fp

theorem LocallyHyperbolic.self [Group.FG G] (h : LocallyHyperbolic G) : WordHyperbolic G := by
  exact (h ⊤ (Group.fg_def.mp inferInstance)).of_equiv Subgroup.topEquiv

def intersectionSwap (H L : Subgroup G) : H.subgroupOf L ≃* L.subgroupOf H where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem LocallyHyperbolic.of_finiteIndex {H : Subgroup G} [H.FiniteIndex]
    (h : LocallyHyperbolic H) : LocallyHyperbolic G := by
  intro L hL
  let _ : Group.FG L := (Group.fg_iff_subgroup_fg L).mpr hL
  let e := intersectionSwap H L
  have hf : Group.FG (L.subgroupOf H) :=
    Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  have hh := h (L.subgroupOf H) ((Group.fg_iff_subgroup_fg _).mp hf)
  exact (hh.of_equiv e.symm).of_finiteIndex

theorem finite_free_generators (G : Type u) [Group G] [Group.FG G] [IsFreeGroup G] :
    Finite (IsFreeGroup.Generators G) := by
  classical
  let _ : Finite (G →* Cp 2) := finite_hom_of_fg
  let v (i j : IsFreeGroup.Generators G) : Cp 2 :=
    Multiplicative.ofAdd (if i = j then 1 else 0)
  let f (i : IsFreeGroup.Generators G) : G →* Cp 2 := IsFreeGroup.lift (v i)
  apply Finite.of_injective f
  intro i j h
  by_contra hn
  have he := DFunLike.congr_fun h (IsFreeGroup.of i)
  change IsFreeGroup.lift (v i) _ = IsFreeGroup.lift (v j) _ at he
  rw [IsFreeGroup.lift_of, IsFreeGroup.lift_of] at he
  have hh := congrArg Multiplicative.toAdd he
  simp [v, Ne.symm hn] at hh

theorem wordHyperbolic_free (G : Type u) [Group G] [Group.FG G] [IsFreeGroup G] :
    WordHyperbolic G := by
  let e := (IsFreeGroup.toFreeGroup G).symm
  refine ⟨IsFreeGroup.Generators G, finite_free_generators G, ⟨⟨e.toMonoidHom,
    e.surjective, ∅, Set.finite_empty, Set.empty_subset _, 0, ?_⟩⟩⟩
  intro x n _ he
  have hx : x = 1 := e.injective (he.trans e.map_one.symm)
  rw [hx, zero_mul]
  exact .empty

theorem locallyHyperbolic_free (G : Type u) [Group G] [IsFreeGroup G] :
    LocallyHyperbolic G := by
  intro L hL
  let _ := (Group.fg_iff_subgroup_fg L).mpr hL
  exact wordHyperbolic_free L

theorem coherent_free (G : Type u) [Group G] [IsFreeGroup G] : Coherent G :=
  (locallyHyperbolic_free G).coherent

end Parafree
