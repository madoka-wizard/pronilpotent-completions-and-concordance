module

public import Parafree.HmlNormalForm
import Lean.Elab.Tactic.Omega

/-!
# Exactness of degree two on all modules inflated from a finite p-group
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cover

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology

variable {α R Q : Type} [Group Q] [CommRing R] {p e : ℕ} [Fact p.Prime] (π : P α →* Q)

abbrev functor {G : Type} [Group G] (π : G →* Q) (R : Type) [CommRing R] (n : ℕ) : Rep.{0} R Q ⥤ ModuleCat R :=
  Rep.resFunctor π ⋙ groupHomology.functor R G n

theorem on_one_chains {M N : Rep.{0} R Q} (f : M ⟶ N) (x : P α →₀ M) :
    chainsMap₁ (B := Rep.res π N) (MonoidHom.id (P α)) (Rep.resMap π f) x =
      Finsupp.mapRange.linearMap f.hom.toLinearMap x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single g m => simp [chainsMap₁]

variable [Finite α] [Finite Q] (hp : IsPGroup p Q)

include hp in
theorem one_mono {M N : Rep.{0} (ZMod (p^e)) Q} (f : M ⟶ N) [Mono f] :
    Mono ((functor π _ 1).map f) := by
  classical
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite α
  let a := fun i => (coordinate hp π e i).some
  let F := (functor π _ 1).map f
  have hf := (Rep.mono_iff_injective f).mp inferInstance
  have ker (x : H1 (Rep.res π M)) (hx : F x = 0) : x = 0 := by
    induction x using H1_induction_on with
    | h z =>
      have he : F (H1π (Rep.res π M) z) =
          H1π (Rep.res π N) (mapCycles₁ (B := Rep.res π N) (MonoidHom.id _)
            (Rep.resMap π f) z) :=
        H1π_comp_map_apply (B := Rep.res π N) (MonoidHom.id _) (Rep.resMap π f) z
      have hb := (H1π_eq_zero_iff (mapCycles₁ (B := Rep.res π N) (MonoidHom.id _)
        (Rep.resMap π f) z)).mp (he.symm.trans hx)
      rw [coe_mapCycles₁,on_one_chains] at hb
      rw [H1π_eq_zero_iff,boundary_iff π hp M a]
      intro i
      apply hf
      rw [map_zero,← (a i).natural M f]
      exact (boundary_iff π hp N a _).mp hb i
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y he
  exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,he,sub_self]))

include hp in
theorem exact_second {S : ShortComplex (Rep.{0} (ZMod (p^e)) Q)}
    (hs : S.ShortExact) : (S.map (functor π _ 2)).ShortExact := by
  have hr := (Rep.shortExact_res π).mpr hs
  have hi := hs.mono_f
  have ho := one_mono π hp S.f
  have hd : groupHomology.δ hr 2 1 rfl = 0 :=
    (mapShortComplex₁_exact hr (show 1 + 1 = 2 from rfl)).mono_g_iff.mp ho
  have hj := hr.mono_f
  exact {
    exact := mapShortComplex₂_exact hr 2
    mono_f := mono_second (e := MonoidHom.id (P α)) Function.injective_id
      (S.map (Rep.resFunctor π)).f
    epi_g := (mapShortComplex₃_exact hr (show 1 + 1 = 2 from rfl)).epi_f_iff.mpr hd}

include hp in
theorem epi_second {M N : Rep.{0} (ZMod (p^e)) Q} (f : M ⟶ N) [Epi f] :
    Epi ((functor π _ 2).map f) := by
  have hs : (ShortComplex.mk _ _ (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel f }
  exact (exact_second π hp hs).epi_g

end Parafree.Pro.Homology.Cover
