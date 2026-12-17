module

public import Parafree.HmlCompleteAC
public import Parafree.ProThrough
import Lean.Elab.Tactic.Omega

/-!
# Subgroups generated on abelianization have all the required nilpotent quotients
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Acyclic

variable {F G Q : Type} [Group F] [Group G] [Group Q] {j : F →* G}

def Full (j : F →* G) : Prop :=
  ∀ x : G, ∃ a : F, Abelianization.of (j a) = Abelianization.of x

theorem Full.abelian (hj : Full j) {B : Type} [CommGroup B] (f : G →* B)
    (hf : ∀ a, f (j a) = 1) (x : G) : f x = 1 := by
  obtain ⟨a,ha⟩ := hj x
  rw [← Abelianization.lift_apply_of f x,← ha,Abelianization.lift_apply_of,hf]

/-- Equality on the specified generators detects homomorphisms to nilpotent groups. -/
theorem Full.agree (hj : Full j) {f g : G →* Q}
    (h : ∀ a, f (j a) = g (j a)) (n : ℕ) (x : G) :
    f x * (g x)⁻¹ ∈ lowerCentral Q n := by
  induction n generalizing x with
  | zero => exact Subgroup.mem_top _
  | succ n ih =>
    let p := quot Q (n+1)
    have hc (z : G) : (p.comp f) z * ((p.comp g) z)⁻¹ ∈ Subgroup.center (Stage Q (n+1)) := by
      rw [MonoidHom.comp_apply,MonoidHom.comp_apply,← map_inv,← map_mul]
      exact Subgroup.mem_center_iff.mpr fun y =>
        (central_last (nil_stage Q (n+1)) (lower_map p n (ih z)) y).symm.eq
    have he := hj.abelian (difference _ _ hc)
      (fun a => (difference_one (h := hc)).mpr (congrArg p (h a))) x
    apply quot_eq_one.mp
    rw [map_mul,map_inv,mul_inv_eq_one]
    exact (difference_one (h := hc)).mp he

theorem Full.nil_ext (hj : Full j) {f g : G →* Q}
    (h : ∀ a, f (j a) = g (j a)) {n : ℕ} (hn : lowerCentral Q n = ⊥) : f = g := by
  apply MonoidHom.ext
  intro x
  have he := hj.agree h n x
  rwa [hn,Subgroup.mem_bot,mul_inv_eq_one] at he

theorem Full.quotients (hj : Full j) (e : G →* Completion F)
    (he : ∀ a, e (j a) = unit F a) (n : ℕ) : Function.Bijective (onStage j n) := by
  let t := (proj F n).comp e
  have ht (a : F) : t (j a) = quot F n a := by rw [MonoidHom.comp_apply,he,proj_unit]
  have h : (onStage j n).comp t = quot G n := hj.nil_ext
    (fun a => by rw [MonoidHom.comp_apply,ht,onStage_quot]) (nil_stage G n)
  constructor
  · intro x y heq
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral F n) x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral F n) y
    have he' : quot G n (j a) = quot G n (j b) := heq
    have hk : (quot G n).ker ≤ t.ker := by
      rw [quot,QuotientGroup.ker_mk']
      exact lowerCentral_le_ker _ (nil_stage _ _)
    exact (ht a).symm.trans ((eq_on_fibers hk he').trans (ht b))
  · intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral G n) y
    exact ⟨t x,DFunLike.congr_fun h x⟩

theorem stage_equiv (e : F ≃* G) (n : ℕ) : Nonempty (Stage F n ≃* Stage G n) := by
  have h (u : F ≃* G) : Function.LeftInverse (onStage u.symm.toMonoidHom n)
      (onStage u.toMonoidHom n) := by
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral F n) x
    change quot F n (u.symm (u a)) = quot F n a
    rw [u.symm_apply_apply]
  refine ⟨MulEquiv.ofBijective (onStage e.toMonoidHom n) ⟨(h e).injective,fun y => ?_⟩⟩
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral G n) y
  exact ⟨quot F n (e.symm a),congrArg (quot G n) (e.apply_symm_apply a)⟩

theorem separated_sub {e : G →* Completion F} (he : Function.Injective e) :
    (⨅ n, lowerCentral G n) = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  apply he
  rw [map_one]
  exact coord_ext fun n => (show proj F n (e x) = 1 from
    lowerCentral_le_ker ((proj F n).comp e) (nil_stage F n) (Subgroup.mem_iInf.mp hx n)).trans
      (map_one _).symm

theorem Full.parafree {α : Type} [Finite α] {j : FreeGroup α →* G} (hj : Full j)
    {e : G →* P α} (hi : Function.Injective e) (he : ∀ a, e (j a) = unit (FreeGroup α) a) :
    IsParafree G (Nat.card α) := by
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  refine ⟨separated_sub hi,fun n => ?_⟩
  obtain ⟨s⟩ := stage_equiv (FreeGroup.freeGroupCongr (Fintype.equivFin α)) n
  exact ⟨(MulEquiv.ofBijective _ (hj.quotients e he n)).symm.trans s⟩

end Parafree.Pro.Homology.Acyclic
