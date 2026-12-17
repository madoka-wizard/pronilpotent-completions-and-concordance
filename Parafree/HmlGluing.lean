module

public import Parafree.HmlClosure
public import Parafree.HmlUniversalStage
import Lean.Elab.Tactic.Omega

/-!
# The acyclic closure as a subgroup of the integral completion
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Acyclic

variable {α B : Type} [Finite α] [Group B] {H L : Subgroup (P α)}

theorem Good.universal (h : Good H) (ac : IsAC B) (f : FreeGroup α →* B) :
    ∃! g : H →* B, g.comp (restrict h.contains) = f := by
  let _ := (Group.fg_iff_subgroup_fg _).mpr h.fg
  exact universal_stage h.full H.subtype_injective (fun _ => rfl) ac f

theorem universal_core (ac : IsAC B) (f : FreeGroup α →* B) :
    ∃! g : core α →* B, g.comp (inclusion α) = f := by
  classical
  have maps (H : Subgroup (P α)) (h : Good H) : ∃ g : H →* B,
      g.comp (restrict h.contains) = f := (h.universal ac f).exists
  choose v hv using maps
  have compare {H L : Subgroup (P α)} (h : Good H) (k : Good L) (i : H ≤ L) :
      v H h = (v L k).comp (Subgroup.inclusion i) :=
    (h.universal ac f).unique (hv H h) (hv L k)
  have pick (x : core α) : ∃ b : B, ∀ (H : Subgroup (P α)) (h : Good H) (hx : x.val ∈ H),
      v H h ⟨x.val,hx⟩ = b := by
    obtain ⟨L,k,hx⟩ := x.property
    refine ⟨v L k ⟨x.val,hx⟩,fun H h hh => ?_⟩
    rw [compare h (h.sup k) le_sup_left,compare k (h.sup k) le_sup_right]
    rfl
  choose g hg using pick
  let G : core α →* B := MonoidHom.mk' g (by
    intro x y
    obtain ⟨H,h,hx⟩ := x.property
    obtain ⟨L,k,hy⟩ := y.property
    have hu : x.val ∈ H ⊔ L := Subgroup.mem_sup_left hx
    have hw : y.val ∈ H ⊔ L := Subgroup.mem_sup_right hy
    rw [← hg _ _ (h.sup k) ((H ⊔ L).mul_mem hu hw),← hg x _ (h.sup k) hu,← hg y _ (h.sup k) hw]
    exact map_mul (v _ (h.sup k)) ⟨_,hu⟩ ⟨_,hw⟩)
  have he : G.comp (inclusion α) = f := by
    apply MonoidHom.ext
    intro a
    exact (hg (inclusion α a) _ initial (initial.contains a)).symm.trans
      (DFunLike.congr_fun (hv _ initial) a)
  refine ⟨G,he,fun u hu => MonoidHom.ext fun x => ?_⟩
  obtain ⟨H,h,hx⟩ := x.property
  have hv' : u.comp h.into = v H h := (h.universal ac f).unique hu (hv H h)
  exact (DFunLike.congr_fun hv' (⟨x.val,hx⟩ : H)).trans (hg x H h hx)

theorem isClosure (α : Type) [Finite α] : IsClosure (inclusion α) :=
  ⟨ac_core α,fun _ _ ac => universal_core ac⟩

theorem canonical_embedding (α : Type) [Finite α] :
    Function.Injective (core α).subtype ∧ (core α).subtype.comp (inclusion α) = base α :=
  ⟨(core α).subtype_injective,rfl⟩

/-- The embedding is independent of the model of the acyclic closure. -/
theorem IsClosure.embeds {j : FreeGroup α →* B} (h : IsClosure j)
    (f : B →* P α) (hf : f.comp j = base α) : Function.Injective f := by
  obtain ⟨u,hu,_⟩ := h.2 _ (ac_core α) (inclusion α)
  obtain ⟨v,hv,_⟩ := universal_core h.1 j
  have h₁ : v.comp u = MonoidHom.id B := (h.2 _ h.1 j).unique
    (by rw [MonoidHom.comp_assoc,hu,hv]) rfl
  have h₂ : f = (core α).subtype.comp u := (h.2 _ (ac_completion (FreeGroup α)) (base α)).unique
    hf (by rw [MonoidHom.comp_assoc,hu]; rfl)
  rw [h₂]
  exact (core α).subtype_injective.comp
    (Function.LeftInverse.injective (show Function.LeftInverse v u from
      fun x => DFunLike.congr_fun h₁ x))

end Parafree.Pro.Homology.Acyclic
