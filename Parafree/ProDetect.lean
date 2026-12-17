module

public import Parafree.ProPair
public import Parafree.LimitCross
import Lean.Elab.Tactic.Omega

/-!
# The separating crossed homomorphism in a finitely generated subgroup
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z

variable {α G J : Type u} [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

open Fractions Submodule Finsupp

variable {e : G →* P α} {Q : Type u} [Group Q]


theorem no_row_at {x y : G} (hp : p.Prime)
    (h₁ : DistinguishesAt p e x y) (h₂ : DistinguishesAt p e y x)
    (q : G →* Q) (hr : TestResidual p e q) (a : GroupRing Q p) (ha : a ≠ 0) :
    a • single y 1 ∉ span (GroupRing Q p) (rows ((regular Q p).comp q) x) := by
  intro ht
  obtain ⟨b,hb⟩ := evaluate_row.{u,u,u} ht
  obtain ⟨P,hP,hf,hP',f,hf'',hf'⟩ := detect_ring hr ha
  let _ := Fintype.ofFinite P
  apply hf'
  refine (no_pair_at hp hP' h₁ h₂ (f.comp q) hf'' (a := push p f b) ?_).2
  intro d hd
  refine hb (push p f) d ?_
  intro g k
  change d (g*k) = _ + push p f (regular Q p (q g)) * _
  rw [push_reg]
  exact hd _ _


variable (M : Model Q p) (U : Subgroup Q)

theorem open_cross_at (hp : p.Prime) (hi : Indicable Q) (hv : VirtAb Q)
    {x y : G}
    (h₁ : DistinguishesAt p e x y) (h₂ : DistinguishesAt p e y x) (q : G →* U) (hr : TestResidual p e q) :
    ∃ d : G → M.D, Cross (M.act.comp (U.subtype.comp q)) d ∧
      d x = 0 ∧ d y ≠ 0 ∧ ∀ g, d g ∈ hull M.act U := by
  let S := hull M.act U
  let f : GroupRing U p →+* S :=
    (M.on U).codRestrict S.toSubring (M.on_mem_hull U hp)
  have hf : Function.Injective f := fun _ _ he => M.on_inj U (congrArg Subtype.val he)
  have hL : ∀ a, Left f.range a := by
    intro a
    have ho := leftOre_range _ (M.on_inj U)
      (group_left_ore hp (hi.subgroup U) (hv.subgroup U))
    obtain ⟨_,⟨b,rfl⟩,hb,c,hc⟩ := ho.clear (M.hull_le U a.property)
    exact ⟨f b,⟨b,rfl⟩,fun h => hb (congrArg Subtype.val h),c,Subtype.ext hc⟩
  obtain ⟨d,hd,hx,hy⟩ := exists_cross_of_fraction hf hL (no_row_at hp h₁ h₂ q hr)
  refine ⟨fun g => (d g).val,?_,congrArg Subtype.val hx,fun e => hy (Subtype.ext e),
    fun g => (d g).property⟩
  intro g k
  have hh : (d (g*k)).val = (d g).val + M.on U (regular U p (q g)) * (d k).val :=
    congrArg Subtype.val (hd g k)
  rw [M.on_reg] at hh
  exact hh


theorem detects_image_at (M : Model Q p) (hp : p.Prime)
    (hi : Indicable Q) (hv : VirtAb Q)
    {B : Subgroup G} [B.FiniteIndex]
    {x y : B} (h₁ : DistinguishesAt p (e.comp B.subtype) x y) (h₂ : DistinguishesAt p (e.comp B.subtype) y x)
    (q : G →* Q) (hs : Function.Surjective q) (hk : q.ker ≤ B) (hr : TestResidual p e q) :
    Detects (M.act.comp q) x.val y.val := by
  let U := B.map q
  let _ : U.FiniteIndex := Subgroup.finiteIndex_iff.mpr (ne_zero_of_dvd_ne_zero
    (Subgroup.finiteIndex_iff.mp (inferInstance : B.FiniteIndex)) (B.index_map_dvd hs))
  let t : B →* U := (q.comp B.subtype).codRestrict U
    (fun g => Subgroup.mem_map.mpr ⟨_,g.property,rfl⟩)
  obtain ⟨d,hd,hx,hy,hu⟩ := open_cross_at M U hp hi hv h₁ h₂ t
    (hr.sub B U t (fun _ => rfl))
  refine separate_induced B (M.act.comp q) d
    ((M.independent U hp hi hv).pullback q hk) hd ?_ hx hy
  have hh : hull M.act U ≤ hull (M.act.comp q) B := by
    refine Subfield.closure_mono ?_
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨z,hz,rfl⟩ := Subgroup.mem_map.mp hg
    exact ⟨_,hz,rfl⟩
  exact fun g => hh (hu g)


open Filter

theorem tower_detects [Group.FG G] (he : Function.Injective e)
    (T : Tower G) (hp : p.Prime) (hc : ∀ i, ClosedAt p e (T.N i))
    (hf : ∀ H, OpenAt p e H → ∃ i, T.H i ≤ H)
    (L : T.stages hp) {x y : G} (hn : ¬ Commute x y) :
    Detects (T.limitModel hp L).act x y := by
  obtain ⟨B,hx,hy,hB,h₁,h₂⟩ := pair_at he hp hn
  obtain ⟨j,hj⟩ := hf _ hB
  let _ := hB.finiteIndex
  rw [T.limit_act]
  apply L.detects
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop j)] with i hi
  refine detects_image_at (T.model hp i) hp (T.indicable i) (T.virtAb i)
    h₁ h₂ _ (QuotientGroup.mk'_surjective _) ?_ ?_
  · rw [QuotientGroup.ker_mk']
    exact (T.le i).trans ((T.desc hi).trans hj)
  apply ClosedAt.testResidual _ (QuotientGroup.mk'_surjective _)
  rw [QuotientGroup.ker_mk']
  exact hc i

end Parafree.Pro
