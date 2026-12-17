module

public import Parafree.FiberAction
public import Parafree.RelativeExchange
import Lean.Elab.Tactic.Omega

/-!
# Moving a distinguished generator into the base subgroup
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

variable {α : G ≃* G} {Y B : Finset G}

def step (α : G ≃* G) (U : Subgroup G) : Subgroup G := U ⊔ U.map α.toMonoidHom

theorem step_in (α : G ≃* G) (hx : x ∈ U) : α x ∈ step α U :=
  (show U.map α.toMonoidHom ≤ step α U from le_sup_right)
    (Subgroup.mem_map.mpr ⟨_,hx,rfl⟩)

theorem step_le (h : U ≤ V) (hs : ∀ t ∈ U, α t ∈ V) : step α U ≤ V := by
  apply sup_le h
  intro t ht
  obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp ht
  exact hs a ha

theorem le_step : U ≤ step α U := le_sup_left

theorem step_mono (h : U ≤ V) : step α U ≤ step α V :=
  step_le (h.trans le_step) (fun _ hx => step_in α (h hx))

theorem step_move (h : Generates U W {x}) (b : Generates W (step α U) B) :
    Generates W (step α W) (insert (α x) (B : Set G)) := by
  refine ⟨le_step,Set.insert_subset (step_in α (h.mem rfl))
    (fun _ ht => step_mono h.le (b.mem ht)),?_⟩
  intro Z hz hm
  have ha := b.least hz (fun _ ht => hm (Or.inr ht))
  have hsub : W ≤ Z.comap α.toMonoidHom :=
    h.least (fun _ ht => ha (step_in α ht)) (Set.singleton_subset_iff.mpr (hm (Or.inl rfl)))
  exact step_le hz (fun _ ht => hsub ht)

theorem extension_tail (h : Generates U W {x}) (b : Generates W (step α U) B)
    (hn : α x ∉ step α U)
    (he : Extends W (step α W) (insert (α x) (B : Set G))) :
    Extends (step α U) (step α W) {α x} := by
  classical
  intro D _ f z hf
  let v (g : G) := if g = α x then z g else f g
  obtain ⟨k,hk,h₁,h₂⟩ := he D f v (hf.restrict b.le)
  refine ⟨k,hk,b.eq_law (hk.restrict (step_mono h.le)) hf h₁ ?_,?_⟩
  · intro t ht
    have ht' : t ≠ α x := fun e => hn (e ▸ b.mem ht)
    rw [h₂ t (Or.inr ht)]
    exact if_neg ht'
  rintro _ rfl
  rw [h₂ _ (Or.inl rfl)];exact if_pos rfl

theorem extension_back (h : Generates U W {x})
    (he : Extends (step α U) (step α W) {α x}) : Extends U W {x} := by
  intro D _ f z hf
  let R := U.map α.toMonoidHom
  have hl : Law R (f ∘ α.symm) := by
    intro a ha b hb
    obtain ⟨a,ha₀,rfl⟩ := Subgroup.mem_map.mp ha
    obtain ⟨b,hb₀,rfl⟩ := Subgroup.mem_map.mp hb
    change f (α.symm (α a * α b)) = f (α.symm (α a)) * f (α.symm (α b))
    rw [map_mul,α.symm_apply_apply,α.symm_apply_apply,hf _ ha₀ _ hb₀]
  obtain ⟨ρ,hρ,hu⟩ := perm_extension (V := step α U) hl
  let p : Equiv.Perm ((G ⧸ R) × D) :=
    ⟨fun a => (a.1,z x * a.2),fun a => (a.1,(z x)⁻¹ * a.2),
      fun a => by simp,fun a => by simp⟩
  obtain ⟨σ,hσ,h₁,h₂⟩ := he _ ρ (fun _ => p) hρ
  let o (d : D) : (G ⧸ R) × D := (Dehn.Extension.start R,d)
  have hs : Law W (σ ∘ α) := by
    intro a ha b hb
    simp only [Function.comp_apply,map_mul,hσ _ (step_in _ ha) _ (step_in _ hb)]
  apply Carries.recover hs (o := o) (fun _ _ e => congrArg Prod.snd e) h f z
  · intro a ha d
    change σ (α a) (o d) = _
    rw [h₁ _ (step_in α ha)]
    have hh := hu (α a) (Subgroup.mem_map.mpr ⟨a,ha,rfl⟩) d
    rw [Function.comp_apply,α.symm_apply_apply] at hh
    exact hh
  intro a ha
  rw [Set.mem_singleton_iff] at ha
  subst a
  intro d
  change σ (α x) (o d) = _
  rw [h₂ _ rfl]
  rfl

end Parafree.Coherence
