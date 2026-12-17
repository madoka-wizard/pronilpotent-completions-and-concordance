module

public import Parafree.MappingTorusFP
import Lean.Elab.Tactic.Omega

/-!
# Restricting to an arbitrary finitely generated subgroup
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]


theorem normalize (χ : G →* Multiplicative ℤ) (hn : ¬ ∀ x, χ x = 1) :
    ∃ (φ : G →* Multiplicative ℤ), Nonempty (Splitting φ) ∧ φ.ker = χ.ker := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := χ.range)
  obtain ⟨t,ht⟩ := g.property
  have he (x : G) : ∃ z : ℤ, χ x = χ t ^ z := by
    obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨χ x,x,rfl⟩)
    exact ⟨z,by rw [ht];exact congrArg Subtype.val hz.symm⟩
  let d := (χ t).toAdd
  have hd : d ≠ 0 := by
    intro hz
    have hu : χ t = 1 := Multiplicative.toAdd.injective hz
    apply hn
    intro x
    obtain ⟨z,hz⟩ := he x
    rw [hz,hu,one_zpow]
  choose n h using he
  have hval (x : G) : (χ x).toAdd = n x * d := by
    have hh := congrArg Multiplicative.toAdd (h x)
    rw [toAdd_zpow,zsmul_eq_mul,Int.cast_id] at hh
    exact hh
  let φ : G →* Multiplicative ℤ :=
    { toFun := fun x => Multiplicative.ofAdd (n x)
      map_one' := by
        change Multiplicative.ofAdd (n 1) = 1
        apply Multiplicative.toAdd.injective
        change n 1 = 0
        apply mul_right_cancel₀ hd
        rw [← hval,map_one,toAdd_one,zero_mul]
      map_mul' := by
        intro x y
        apply Multiplicative.toAdd.injective
        change n (x*y) = n x + n y
        apply mul_right_cancel₀ hd
        rw [add_mul,← hval,← hval,← hval,map_mul,toAdd_mul] }
  have ht' : n t = 1 := mul_right_cancel₀ hd (by rw [← hval,one_mul])
  refine ⟨φ,⟨t,ht'⟩,?_⟩
  ext x
  simp only [MonoidHom.mem_ker,← Multiplicative.toAdd.injective.eq_iff,toAdd_one]
  change n x = 0 ↔ (χ x).toAdd = 0
  rw [hval,mul_eq_zero,or_iff_left hd]

theorem free_kernel_fp [Group.FG G] (χ : G →* Multiplicative ℤ)
    [IsFreeGroup χ.ker] (hr : ResiduallyP G 2) : Group.IsFinitelyPresented G := by
  by_cases hn : ∀ x, χ x = 1
  · have he : χ.ker = ⊤ := top_unique (fun x _ => MonoidHom.mem_ker.mpr (hn x))
    have h : IsFreeGroup (⊤ : Subgroup G) := he ▸ (inferInstance : IsFreeGroup χ.ker)
    let _ : IsFreeGroup G := IsFreeGroup.ofMulEquiv Subgroup.topEquiv
    exact (wordHyperbolic_free G).fp
  obtain ⟨φ,⟨s⟩,he⟩ := normalize χ hn
  let _ : IsFreeGroup φ.ker := he.symm ▸ (inferInstance : IsFreeGroup χ.ker)
  exact mapping_fp s (Almost.on_subgroup hr φ.ker.subtype_injective)

theorem coherent (χ : G →* Multiplicative ℤ) [IsFreeGroup χ.ker]
    (hr : ResiduallyP G 2) : Coherent G := by
  intro L hL
  let _ : Group.FG L := (Group.fg_iff_subgroup_fg L).mpr hL
  let _ : IsFreeGroup (χ.comp L.subtype).ker :=
    IsFreeGroup.ofMulEquiv (intersectionSwap χ.ker L).symm
  exact free_kernel_fp (χ.comp L.subtype) (Almost.on_subgroup hr L.subtype_injective)

end Parafree.Coherence
