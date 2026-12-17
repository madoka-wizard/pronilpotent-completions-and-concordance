module

public import Parafree.HmlDescent
public import Parafree.HmlDerived
public import Parafree.HmlSupport
import Lean.Elab.Tactic.Omega

/-!
# Homology of all subgroups, with arbitrary actions
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology

open CategoryTheory CategoryTheory.Limits groupHomology

universe u

variable {α G k : Type u} [Group G] [CommRing k] {e : G →* P α}

/-- Finite generation is needed only for a group supporting one given chain. -/
theorem vanishes (he : Function.Injective e) (M : Rep.{u} k G) : Bounds.Vanishes M 3 := by
  rintro (_|n) hn
  · omega
  apply vanishing_of_fg M n
  intro H hH
  let _ := (Group.fg_iff_subgroup_fg H).mpr hH
  exact vanishes_of_pd (local_pd k (e := e.comp H.subtype) (he.comp H.subtype_injective)) _ _ hn

theorem on_subgroup (B : Subgroup (P α)) (M : Rep.{u} k B) (n : ℕ) (hn : 3 ≤ n) :
    IsZero (groupHomology M n) :=
  vanishes B.subtype_injective M n hn

theorem homology_additive (k G : Type u) [CommRing k] [Group G] (n : ℕ) :
    (groupHomology.functor k G n).Additive where
  map_add {A B} f g := by
    have hc : chainsMap (MonoidHom.id G) (f + g) =
        chainsMap (MonoidHom.id G) f + chainsMap (MonoidHom.id G) g := by
      apply HomologicalComplex.hom_ext
      intro i
      apply ModuleCat.hom_ext
      apply Finsupp.lhom_ext
      intro x a
      change (chainsMap (MonoidHom.id G) (f + g)).f i (Finsupp.single x a) =
        (chainsMap (MonoidHom.id G) f).f i (Finsupp.single x a) +
        (chainsMap (MonoidHom.id G) g).f i (Finsupp.single x a)
      rw [chainsMap_f_single,chainsMap_f_single,chainsMap_f_single,← Finsupp.single_add]
      rfl
    change groupHomology.map (MonoidHom.id G) (f+g) n = _
    rw [groupHomology.map,hc,HomologicalComplex.homologyMap_add]
    rfl

theorem mono_second (he : Function.Injective e) {M N : Rep.{u} k G}
    (f : M ⟶ N) [Mono f] : Mono ((groupHomology.functor k G 2).map f) := by
  have hs : (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f }
  exact (mapShortComplex₁_exact hs (show 2 + 1 = 3 from rfl)).mono_g_iff.mpr
    ((vanishes he (cokernel f) 3 le_rfl).eq_of_src _ _)

/-- The coefficient group need only be torsion-free as an abelian group. -/
theorem second_torsionFree (he : Function.Injective e) (M : Rep.{u} k G)
    [IsAddTorsionFree M] : IsAddTorsionFree (groupHomology M 2) := by
  let _ := homology_additive k G 2
  constructor
  intro m hm
  have hi : Mono (m • 𝟙 M) := by
    rw [Rep.mono_iff_injective, Rep.nsmul_hom]
    exact IsAddTorsionFree.nsmul_right_injective hm
  have hh := mono_second he (m • 𝟙 M)
  rw [Functor.map_nsmul,CategoryTheory.Functor.map_id,ModuleCat.mono_iff_injective] at hh
  exact hh

/-- The asserted answer in degree three includes bases of arbitrary cardinality. -/
theorem third (α : Type u) :
    IsZero (groupHomology (Rep.trivial (ULift.{u} ℤ) (P α) (ULift.{u} ℤ)) 3) :=
  vanishes (e := MonoidHom.id _) Function.injective_id _ _ le_rfl

end Parafree.Pro.Homology
