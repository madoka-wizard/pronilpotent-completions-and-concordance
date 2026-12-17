module

public import Parafree.HmlCompare
import Lean.Elab.Tactic.Omega

/-!
# Exact sequences and the comparison map for a regular coefficient module
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cover

open CategoryTheory CategoryTheory.Limits Finsupp Family

variable {Q R : Type} [Group Q] [CommRing R] {K M N : Rep.{0} R Q}

theorem module_exact (S : ShortComplex (ModuleCat.{0} R)) :
    S.Exact ↔ Function.Exact S.f S.g := by
  rw [ShortComplex.moduleCat_exact_iff]
  constructor
  · intro h
    apply Function.Exact.of_comp_of_mem_range _ h
    funext x
    change S.g (S.f x) = 0
    rw [← ModuleCat.comp_apply,S.zero]
    rfl
  · exact fun h x => (h x).mp

theorem exact_underlying (S : ShortComplex (Rep.{0} R Q)) :
    S.Exact ↔ Function.Exact S.f.hom S.g.hom := by
  let U := forget₂ (Rep.{0} R Q) (ModuleCat.{0} R)
  rw [← ShortComplex.exact_map_iff_of_faithful S U,module_exact]
  rfl

theorem push_exact (f : K ⟶ M) (g : M ⟶ N) (he : Function.Exact f.hom g.hom) :
    Function.Exact (push f) (push g) := by
  classical
  intro x
  constructor
  · intro hx
    have hc (i : Bits) : g.hom (x i) = 0 :=
      DFunLike.congr_fun hx i
    choose y hy using fun i => (he (x i)).mp (hc i)
    let t := fun i => if i ∈ x.support then y i else 0
    let u : Bits →₀ K := onFinset x.support t (by
      intro i hi
      by_contra hn
      exact hi (if_neg hn))
    refine ⟨u,Finsupp.ext fun i => ?_⟩
    change f.hom (t i) = x i
    by_cases h : i ∈ x.support
    · exact (congrArg f.hom (if_pos h)).trans (hy i)
    · rw [show t i = 0 from if_neg h,map_zero,notMem_support_iff.mp h]
  · rintro ⟨y,rfl⟩
    exact Finsupp.ext fun i => (he (f.hom (y i))).mpr ⟨_,rfl⟩

def ExactOn (F : Rep.{0} R Q ⥤ ModuleCat.{0} R) [F.Additive] : Prop :=
  ∀ {S : ShortComplex (Rep.{0} R Q)}, S.ShortExact → (S.map F).ShortExact

variable {F : Rep.{0} R Q ⥤ ModuleCat.{0} R} [F.Additive] (hF : ExactOn F)
    (z : Bits → F.obj (regular R Q))

include hF in
theorem map_surj (f : M ⟶ N) (hf : Function.Surjective f.hom) :
    Function.Surjective (F.map f) := by
  have he := (Rep.epi_iff_surjective f).mpr hf
  have hs : (ShortComplex.mk _ _ (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel f }
  exact (ModuleCat.epi_iff_surjective _).mp (hF hs).epi_g

include hF in
theorem onto_middle {S : ShortComplex (Rep.{0} R Q)} (hs : S.ShortExact)
    (h₁ : Onto F z S.X₁) (h₃ : Onto F z S.X₃) : Onto F z S.X₂ := by
  intro x
  obtain ⟨u,hu⟩ := h₃ (F.map S.g x)
  obtain ⟨v,rfl⟩ := push_surj S.g ((Rep.epi_iff_surjective _).mp hs.epi_g) u
  have hz : F.map S.g (x - compare F z v) = 0 := by
    rw [map_sub,commute,hu,sub_self]
  have hex : Function.Exact (F.map S.f) (F.map S.g) :=
    (module_exact _).mp (hF hs).exact
  obtain ⟨u,hu⟩ := (hex _).mp hz
  obtain ⟨w,rfl⟩ := h₁ u
  refine ⟨push S.f w + v,?_⟩
  rw [map_add,← commute,hu,sub_add_cancel]

include hF in
theorem injective_middle {S : ShortComplex (Rep.{0} R Q)} (hs : S.ShortExact)
    (h₁ : InjectiveAt F z S.X₁) (h₃ : InjectiveAt F z S.X₃) : InjectiveAt F z S.X₂ := by
  intro x y he
  have hg : push S.g (x-y) = 0 := by
    apply h₃
    rw [← commute,map_zero,map_sub,he,sub_self,map_zero]
  have hex := push_exact S.f S.g ((exact_underlying _).mp hs.exact)
  obtain ⟨w,hw⟩ := (hex _).mp hg
  have h : w = 0 := by
    apply h₁
    apply (ModuleCat.mono_iff_injective _).mp (hF hs).mono_f
    change F.map S.f (compare F z w) = F.map S.f (compare F z 0)
    rw [commute,hw,map_sub,he,sub_self,map_zero,map_zero]
  exact sub_eq_zero.mp (hw.symm.trans (h ▸ map_zero _))

include hF in
theorem injective_right {S : ShortComplex (Rep.{0} R Q)} (hs : S.ShortExact)
    (h₁ : Onto F z S.X₁) (h₂ : InjectiveAt F z S.X₂) : InjectiveAt F z S.X₃ := by
  intro x y he
  obtain ⟨w,hw⟩ := push_surj S.g ((Rep.epi_iff_surjective _).mp hs.epi_g) (x-y)
  have hg : F.map S.g (compare F z w) = 0 := by rw [commute,hw,map_sub,he,sub_self]
  have hex : Function.Exact (F.map S.f) (F.map S.g) :=
    (module_exact _).mp (hF hs).exact
  obtain ⟨u,hu⟩ := (hex _).mp hg
  obtain ⟨v,rfl⟩ := h₁ u
  rw [commute] at hu
  have hs' := push_exact S.f S.g ((exact_underlying _).mp hs.exact)
  exact sub_eq_zero.mp (hw.symm.trans ((hs' _).mpr ⟨v,h₂ hu⟩))

end Parafree.Pro.Homology.Cover
