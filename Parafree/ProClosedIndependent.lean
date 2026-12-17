module

public import Parafree.ProDetect
public import Parafree.PolyOre
import Lean.Elab.Tactic.Omega

/-!
# Independence for closed subgroups and passage to subgroups
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w

open Fractions

variable {α G : Type u} [Group G] {Q : Type w} [Group Q] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H N : Subgroup G} {p : ℕ} {e : G →* P α}

theorem independent_comap (f : G →* Q) {V : Subgroup Q} {τ : Q →* D}
    (hi : Independent τ V) : Independent (τ.comp f) (V.comap f) := by
  have hc : hull (τ.comp f) (V.comap f) ≤ hull τ V := by
    refine Subfield.closure_mono ?_
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨_,hg,rfl⟩
  intro x hx ho
  apply hi x (hc hx)
  clear hx
  induction ho with
  | zero => exact .zero
  | @term x g h₁ hg => exact Exterior.term (g := f g) (hc h₁) hg
  | add _ _ h₁ h₂ => exact .add h₁ h₂

theorem independent_closed (hi : ∀ U, OpenAt p e U → Independent σ U)
    (h : ClosedAt p e H) : Independent σ H := by
  intro x hx ho
  suffices ∃ U, OpenAt p e U ∧ H ≤ U ∧ ∀ V, H ≤ V → V ≤ U → Outside σ V x by
    obtain ⟨U,hu,h₁,h₂⟩ := this
    exact hi _ hu x (hull_mono h₁ hx) (h₂ _ h₁ le_rfl)
  clear hx
  induction ho with
  | zero => exact ⟨⊤,open_top _ _,le_top,fun _ _ _ => .zero⟩
  | @term a g ha hg =>
    obtain ⟨U,hu,hU,hn⟩ := h _ hg
    exact ⟨U,hu,hU,fun V h₁ h₂ => .term (hull_mono h₁ ha) (mt (@h₂ g) hn)⟩
  | add _ _ ih ih' =>
    obtain ⟨U,hu,hu',hu''⟩ := ih
    obtain ⟨V,hv,hv',hv''⟩ := ih'
    exact ⟨_,hu.inf hv,le_inf hu' hv',fun W h₁ h₂ =>
      .add (hu'' W h₁ (h₂.trans inf_le_left)) (hv'' W h₁ (h₂.trans inf_le_right))⟩

theorem OpenAt.ambient (h : OpenAt p e H) :
    ∃ V : Subgroup (P α), OpenAt p (MonoidHom.id _) V ∧ V.comap e = H := by
  obtain ⟨R,hr,hf,hR,q,hq,hk⟩ := h
  let V := (H.map (q.comp e)).comap q
  refine ⟨V,(small_test hR hq (MonoidHom.id _)).openAt.mono (MonoidHom.ker_le_comap q _),?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := Subgroup.mem_map.mp (show (q.comp e) x ∈ H.map (q.comp e) from hx)
    have hm : y⁻¹*x ∈ H := hk (MonoidHom.mem_ker.mpr
      (by rw [map_mul,map_inv,he,inv_mul_cancel]))
    simpa using H.mul_mem hy hm
  exact fun hx => Subgroup.mem_map.mpr ⟨_,hx,rfl⟩

end Parafree.Pro
