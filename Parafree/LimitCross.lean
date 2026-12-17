module

public import Parafree.InduceCross
public import Parafree.OpenCross
public import Parafree.TowerResidual
public import Parafree.AffineStep
import Lean.Elab.Tactic.Omega

/-!
# Separation over the limit division ring
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {Q : Type u} [Group Q] {p : ℕ}




open Filter

def Detects {D : Type v} [DivisionRing D] (σ : G →* D) (x y : G) : Prop :=
  ∃ d : G → D, Cross σ d ∧ d y ≠ (σ y - 1) * (σ x - 1)⁻¹ * d x

theorem Model.detects_image (M : Model Q p) (hp : p.Prime)
    (hi : Indicable Q) (hv : VirtAb Q) (hr : ResiduallyP Q p)
    {B : Subgroup G} [B.FiniteIndex] (h : Lifts B p)
    {x y : B} (h₁ : Distinguishes p x y) (h₂ : Distinguishes p y x)
    (q : G →* Q) (hs : Function.Surjective q) (hk : q.ker ≤ B) :
    Detects (M.act.comp q) x.val y.val := by
  let U := B.map q
  let _ : U.FiniteIndex := Subgroup.finiteIndex_iff.mpr (ne_zero_of_dvd_ne_zero
    (Subgroup.finiteIndex_iff.mp (inferInstance : B.FiniteIndex)) (B.index_map_dvd hs))
  let t : B →* U := (q.comp B.subtype).codRestrict U
    (fun g => Subgroup.mem_map.mpr ⟨_,g.property,rfl⟩)
  obtain ⟨d,hd,hx,hy,hu⟩ := M.open_cross U hp hi hv
    (Almost.on_subgroup hr U.subtype_injective) h h₁ h₂ t
  refine separate_induced B (M.act.comp q) d
    ((M.independent U hp hi hv).pullback q hk) hd ?_ hx hy
  have hh : hull M.act U ≤ hull (M.act.comp q) B := by
    refine Subfield.closure_mono ?_
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨z,hz,rfl⟩ := Subgroup.mem_map.mp hg
    exact ⟨_,hz,rfl⟩
  exact fun g => hh (hu g)

theorem Limit.detects {R : ℕ → Type v} [∀ i, DivisionRing (R i)] (L : Limit R)
    (σ : ∀ i, G →* R i) {x y : G} (h : ∀ᶠ i in along, Detects (σ i) x y) :
    Detects (L.act σ) x y := by
  classical
  have hex (i : ℕ) : ∃ d : G → R i, Cross (σ i) d ∧
      (Detects (σ i) x y → d y ≠ (σ i y-1)*(σ i x-1)⁻¹*d x) := by
    by_cases hn : Detects (σ i) x y
    · obtain ⟨d,hd,hne⟩ := hn
      exact ⟨d,hd,fun _ => hne⟩
    exact ⟨fun _ => 0,fun _ _ => by simp,fun he => False.elim (hn he)⟩
  choose d hd he using hex
  refine ⟨fun g => L.out (fun i => d i g),?_,?_⟩
  · intro g k
    change L.out _ = _ + L.out (fun i => σ i g) * _
    rw [← map_mul,← map_add]
    exact congrArg L.out (funext fun i => hd i _ _)
  let a (g : G) := fun i => σ i g - 1
  have ha (g : G) : L.act σ g - 1 = L.out (a g) := by
    change L.out (fun i => σ i g) - 1 = _
    rw [← L.out.map_one,← L.out.map_sub]
    rfl
  rw [ha,ha,← L.inv,← L.out.map_mul,← L.out.map_mul,ne_eq,L.eq]
  exact fun ht => (h.and ht).exists.elim fun i hi => he i hi.1 hi.2

theorem Tower.detects [Group.FG G] [Nontrivial G] {r : ℕ} (T : Tower G) (hp : p.Prime)
    (h : IsParafree G r) (ht : T.H = pSeries G p)
    (L : T.stages hp) {x y : G} (hn : ¬ Commute x y) :
    Detects (T.limitModel hp L).act x y := by
  obtain ⟨B,hx,hy,hB,hl,⟨j,hj⟩,h₁,h₂⟩ := open_pair h hp (h.residuallyP p hp) hn
  rw [T.limit_act]
  apply L.detects
  have hf (i) : IsPGroup p (G ⧸ T.H i) := by
    have hu : ∃ a : ℕ, (T.H i).index = p ^ a := by rw [ht];exact h.series_index hp i
    obtain ⟨a,ha⟩ := hu
    exact IsPGroup.of_card ((T.H i).index_eq_card.symm.trans ha)
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop j)] with i hi
  refine (T.model hp i).detects_image hp (T.indicable i) (T.virtAb i)
    (T.residual hp hf i) hl h₁ h₂ _ (QuotientGroup.mk'_surjective _) ?_
  rw [QuotientGroup.ker_mk']
  rw [← ht] at hj
  exact (T.le i).trans ((T.desc hi).trans hj)

end Parafree.Fractions
