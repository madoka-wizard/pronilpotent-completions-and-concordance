module

public import Parafree.HmlCentralLift
public import Parafree.HmlPerfect
public import Parafree.HmlPresentation
public import Parafree.ProCovers
import Lean.Elab.Tactic.Omega

/-!
# The universal mapping property on each finitely generated parafree stage
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Acyclic

open Surface
open scoped commutatorElement

variable {α G B I : Type} [Group G] [Group B]

theorem kill_relations [Module.Free ℤ (Ab G)] [Subsingleton (second ℤ G)]
    {π : Word α I →* G} (hp : Function.Surjective π) (hK : π.ker.IsFinitelyNormallyGenerated)
    (e : G →* P α) (he : ∀ a, e (π (left α I a)) = unit (FreeGroup α) a)
    {w : I → Word α I} (hw : Balanced w) (hπ : ∀ i, π (letter α i) = π (w i))
    (ac : IsAC B) (φ : Word α I →* B) (hφ : ∀ i, φ (letter α i) = φ (w i)) :
    π.ker ≤ φ.ker := by
  let N := ⁅(⊤ : Subgroup (Word α I)),π.ker⁆ ⊔ φ.ker
  let q := QuotientGroup.mk' N
  obtain ⟨d,hd,hq⟩ := extend_relative hp q (central_modulo π.ker φ) (left α I) e he
  have hc (a : α) : d (FreeGroup.of (Sum.inl a)) = 1 := by
    simpa only [left,FreeGroup.map.of] using hd (FreeGroup.of a)
  have hv (i : I) : d (letter α i) = 1 := by
    let r := letter α i * (w i)⁻¹
    have hr : r ∈ π.ker := by rw [MonoidHom.mem_ker]; simp only [r,map_mul,map_inv,hπ,mul_inv_cancel]
    have hs : r ∈ φ.ker := by rw [MonoidHom.mem_ker]; simp only [r,map_mul,map_inv,hφ,mul_inv_cancel]
    have ht : d r = 1 := Subtype.ext ((hq r hr).trans
      ((QuotientGroup.eq_one_iff _).mpr (show r ∈ N from (show φ.ker ≤ N from le_sup_right) hs)))
    dsimp only [r] at ht
    rw [map_mul,map_inv,mul_inv_eq_one] at ht
    exact ht.trans (kill_balanced (hw i) d hc)
  have hz : d = 1 := by
    apply FreeGroup.ext_hom
    rintro (a|i)
    · exact hc a
    · exact hv i
  apply kills_image ac hK φ
  intro k hk
  apply (QuotientGroup.eq_one_iff k).mp
  exact (hq k hk).symm.trans (congrArg Subtype.val (show d k = 1 by rw [hz]; rfl))

theorem hom_unique [Group.IsFinitelyPresented G] [Finite α]
    {j : FreeGroup α →* G} (hj : Full j) (ac : IsAC B)
    {f g : G →* B} (h : f.comp j = g.comp j) : f = g := by
  obtain ⟨n,π,hp,rfl⟩ := presentation j
  obtain ⟨w,hw,hπ⟩ := equations hp hj
  let a := fun x => f (π (FreeGroup.of (Sum.inl x)))
  let b := fun x => g (π (FreeGroup.of (Sum.inl x)))
  let x := fun i => f (π (letter α i))
  let y := fun i => g (π (letter α i))
  have ha : a = b := by
    funext u
    have he := DFunLike.congr_fun h (FreeGroup.of u)
    simpa only [a,b,MonoidHom.comp_apply,left,FreeGroup.map.of] using he
  have hf : f.comp π = evaluate a x := split_eval (f.comp π)
  have hg : g.comp π = evaluate b y := split_eval (g.comp π)
  have hx : Solves a w x := fun i =>
    (congrArg f (hπ i)).trans (DFunLike.congr_fun hf (w i))
  have hy : Solves b w y := fun i =>
    (congrArg g (hπ i)).trans (DFunLike.congr_fun hg (w i))
  rw [ha] at hx hf
  have hxy := (ac b w hw).unique hx hy
  rw [hxy,← hg] at hf
  apply MonoidHom.ext
  intro z
  obtain ⟨u,rfl⟩ := hp z
  exact DFunLike.congr_fun hf u

theorem hom_exists [Group.IsFinitelyPresented G] [Finite α]
    [Module.Free ℤ (Ab G)] [Subsingleton (second ℤ G)]
    {j : FreeGroup α →* G} (hj : Full j) (e : G →* P α)
    (he : ∀ a, e (j a) = unit (FreeGroup α) a) (ac : IsAC B) (f : FreeGroup α →* B) :
    ∃ g : G →* B, g.comp j = f := by
  obtain ⟨n,π,hp,rfl⟩ := presentation j
  obtain ⟨w,hw,hπ⟩ := equations hp hj
  obtain ⟨x,hx,_⟩ := ac (fun a => f (FreeGroup.of a)) w hw
  let φ := evaluate (fun a => f (FreeGroup.of a)) x
  have hφ (i : Fin n) : φ (letter α i) = φ (w i) := (eval_var _ _ _).trans (hx i)
  have hk := kill_relations hp (finite_relators hp) e he hw hπ ac φ hφ
  obtain ⟨g,_,hg⟩ := through π φ (MonoidHom.id G) hk hp
  refine ⟨g,MonoidHom.ext fun a => ?_⟩
  exact (hg _ (left α _ a) rfl).trans (DFunLike.congr_fun (eval_left f x) a)

theorem universal_stage [Group.FG G] [Finite α] {j : FreeGroup α →* G}
    (hj : Full j) {e : G →* P α} (hi : Function.Injective e)
    (he : ∀ a, e (j a) = unit (FreeGroup α) a) (ac : IsAC B) (f : FreeGroup α →* B) :
    ∃! g : G →* B, g.comp j = f := by
  have h := hj.parafree hi he
  let _ := Central.parafreeAb h
  let _ := Central.parafree_zero h
  have hp : Group.IsFinitelyPresented G := by
    let _ := local_coherence hi ⊤ (Group.fg_def.mp inferInstance)
    exact Group.IsFinitelyPresented.equiv Subgroup.topEquiv
  obtain ⟨g,hg⟩ := hom_exists hj e he ac f
  exact ⟨g,hg,fun k hk => hom_unique hj ac (hk.trans hg.symm)⟩

end Parafree.Pro.Homology.Acyclic
