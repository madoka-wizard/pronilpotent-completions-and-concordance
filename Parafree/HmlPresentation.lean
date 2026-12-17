module

public import Parafree.HmlDense
public import Mathlib.GroupTheory.FinitelyPresentedGroup
import Lean.Elab.Tactic.Omega

/-!
# Finite normal generators and acyclic equations attached to a generating set
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Acyclic

variable {G α I : Type} [Group G]

/-- Every finite generating set of a finitely presented group has finitely many relators. -/
theorem finite_relators [Group.IsFinitelyPresented G] [Finite I]
    {π : FreeGroup I →* G} (hπ : Function.Surjective π) :
    π.ker.IsFinitelyNormallyGenerated := by
  obtain ⟨n,p,hp,S,hS,hker⟩ := (inferInstance : Group.IsFinitelyPresented G)
  obtain ⟨f,hf⟩ := free_lift π hπ p
  obtain ⟨g,hg⟩ := free_lift p hp π
  let d : I → FreeGroup I := fun i => FreeGroup.of i * (f (g (FreeGroup.of i)))⁻¹
  let T := f '' S ∪ Set.range d
  let N := Subgroup.normalClosure T
  have hf' (x) : π (f x) = p x := DFunLike.congr_fun hf x
  have hg' (x) : p (g x) = π x := DFunLike.congr_fun hg x
  refine ⟨T,(hS.image f).union (Set.finite_range d),le_antisymm ?_ ?_⟩
  · apply Subgroup.normalClosure_le_normal
    rintro y (⟨x,hx,rfl⟩|⟨i,rfl⟩)
    · rw [SetLike.mem_coe,MonoidHom.mem_ker,hf',← MonoidHom.mem_ker,hker.symm]
      exact Subgroup.subset_normalClosure hx
    · change π (FreeGroup.of i * (f (g (FreeGroup.of i)))⁻¹) = 1
      rw [map_mul,map_inv,hf',hg',mul_inv_cancel]
  let q := QuotientGroup.mk' N
  have hk : p.ker ≤ (q.comp f).ker := by
    rw [← hker]
    apply Subgroup.normalClosure_le_normal
    intro x hx
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure (Set.mem_union_left _ ⟨x,hx,rfl⟩))
  have he : q = (q.comp f).comp g := by
    apply FreeGroup.ext_hom
    intro i
    have hz : q (d i) = 1 := (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure (Set.mem_union_right _ ⟨i,rfl⟩))
    dsimp only [d] at hz
    rw [map_mul,map_inv,mul_inv_eq_one] at hz
    exact hz
  intro x hx
  have hz : p (g x) = 1 := (hg' _).trans hx
  apply (QuotientGroup.eq_one_iff x).mp
  exact (DFunLike.congr_fun he x).trans (hk hz)

abbrev left (α I : Type) := FreeGroup.map (Sum.inl : α → α ⊕ I)
abbrev letter (α : Type) (i : I) := FreeGroup.of (Sum.inr i : α ⊕ I)

theorem split_eval (f : Word α I →* G) :
    f = evaluate (fun a => f (FreeGroup.of (Sum.inl a))) (fun i => f (letter α i)) := by
  apply FreeGroup.ext_hom
  rintro (a|i) <;> simp [letter]

theorem eval_left (f : FreeGroup α →* G) (v : I → G) :
    (evaluate (fun a => f (FreeGroup.of a)) v).comp (left α I) = f := by
  apply FreeGroup.ext_hom
  intro a
  simp [left]

theorem equations {π : Word α I →* G} (hp : Function.Surjective π)
    (hj : Full (π.comp (left α I))) :
    ∃ w : I → Word α I, Balanced w ∧ ∀ i, π (letter α i) = π (w i) := by
  have hc : (commutator (Word α I)).map π = commutator G := by
    rw [map_commutator_eq,MonoidHom.range_eq_top.mpr hp,commutator_def]
  have hl : (exponent α I).comp (left α I) = 1 := by
    apply FreeGroup.ext_hom
    intro a
    simp [left,exponent]
  have hw (i : I) : ∃ w : Word α I, exponent α I w = 1 ∧ π (letter α i) = π w := by
    obtain ⟨a,ha⟩ := hj (π (letter α i))
    have ht : (π (left α I a))⁻¹ * π (letter α i) ∈ (commutator (Word α I)).map π := by
      rw [hc,← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
      exact ha
    obtain ⟨z,hz,hz'⟩ := ht
    have h₁ : exponent α I (left α I a) = 1 := DFunLike.congr_fun hl a
    have h₂ : exponent α I z = 1 := Abelianization.commutator_subset_ker _ hz
    exact ⟨left α I a * z,by rw [map_mul,h₁,h₂,one_mul],by rw [map_mul,hz',mul_inv_cancel_left]⟩
  choose w hw₁ hw₂ using hw
  exact ⟨w,hw₁,hw₂⟩

theorem presentation [Group.IsFinitelyPresented G] (j : FreeGroup α →* G) :
    ∃ (n : ℕ) (π : Word α (Fin n) →* G), Function.Surjective π ∧ π.comp (left α _) = j := by
  obtain ⟨n,p,hp,_⟩ := (inferInstance : Group.IsFinitelyPresented G)
  let v : Fin n → G := fun i => p (FreeGroup.of i)
  let π := evaluate (fun a => j (FreeGroup.of a)) v
  have he : π.comp (FreeGroup.map (Sum.inr : Fin n → α ⊕ Fin n)) = p := by
    apply FreeGroup.ext_hom
    intro i
    simp [π,v]
  refine ⟨n,π,fun x => ?_,eval_left j v⟩
  obtain ⟨y,rfl⟩ := hp x
  exact ⟨_,DFunLike.congr_fun he y⟩

end Parafree.Pro.Homology.Acyclic
