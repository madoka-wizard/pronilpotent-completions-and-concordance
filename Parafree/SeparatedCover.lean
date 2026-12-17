module

public import Parafree.PowerUniversal
import Lean.Elab.Tactic.Omega

/-!
# A cyclic cover with separated associated subgroups
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {χ : G →* Multiplicative ℤ} {s : Splitting χ} {U : Subgroup χ.ker}
    {X : Type u} [Group X] {f : χ.ker → X} {a d : X} {m : ℕ} {Y : Finset χ.ker}
    {D₀ : Subgroup χ.ker}

variable [IsFreeGroup χ.ker] {V : Subgroup χ.ker}

theorem power_hnn (hr : ResiduallyP χ.ker 2)
    (hu : U.FG) (hd : D₀ ≤ U) (hy : Generates U (step (action s) U) Y)
    (hm : Optimum (action s) D₀ Y.card) (hpos : 0 < m) (hs : Seed s U)
    (hsep : ∀ g ∈ band (action s) U m, ∀ x ∈ U,
      g * (action s ^ m) x * g⁻¹ ∈ U → x = 1) :
    Nonempty (SplitHNN (cyclicCover χ m)) := by
  let V := band (action s) U m
  let A := U.subgroupOf V
  have huv : U ≤ V := band_initial
  let e : A ≃* U := Subgroup.subgroupOfEquivOfLe huv
  let β : A →* V :=
    { toFun := fun x => ⟨(action s ^ m) x.val.val,pow_in_band (U := U) x.property _ _⟩
      map_one' := Subtype.ext (map_one (action s ^ m))
      map_mul' := fun x y => Subtype.ext (map_mul (action s ^ m) x.val.val y.val.val) }
  obtain ⟨S,hS,hg,he,_⟩ := band_basis hr hu hd hy hm m
  obtain ⟨c⟩ := complement_of_relative hg hS he
  let _ : Group.FG U := (Group.fg_iff_subgroup_fg _).mpr hu
  let _ : Group.FG V := (Group.fg_iff_subgroup_fg _).mpr (band_fg hu (action s) m)
  have ha : A.FG := (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective)
  refine ⟨{
    B := V, A := A, fgA := ha, comp := c, β := β, mono := ?_, separated := ?_,
    i := baseMap s U m, inj := ?_, t := s.liftPower m, rel := ?_, gen := hs.covers hpos,
    univ := ?_ }⟩
  · intro x y heq
    exact Subtype.ext (Subtype.ext ((action s ^ m).injective (congrArg Subtype.val heq)))
  · intro b x hx
    exact Subtype.ext (Subtype.ext (hsep _ b.property x.val.val x.property hx))
  · intro x y heq
    exact Subtype.ext (Subtype.ext (congrArg (fun z : cyclicCover χ m => z.val) heq))
  · intro x
    exact Subtype.ext (action_pow s m x.val.val).symm
  intro X _ φ a h
  obtain ⟨f,hf,hf'⟩ := Law.extend φ
  have hx (x : χ.ker) (hx : x ∈ U) : f ((action s ^ m) x) = a * f x * a⁻¹ := by
    let y : A := ⟨⟨x,huv hx⟩,hx⟩
    exact (hf' (β y)).trans ((h y).trans
      (congrArg (fun z => a*z*a⁻¹) (hf' y.val).symm))
  obtain ⟨k,hk,hb⟩ := power_universal hr hu hd hy hm hpos hs hf hx
  exact ⟨k,hk,fun b => (hb b).trans (hf' b)⟩

theorem separated_cover [Group.FG G] (s : Splitting χ)
    (hr : ResiduallyP G 2) (he : Height.Restricted χ) : HasSplitCover G := by
  have hr' := Almost.on_subgroup hr χ.ker.subtype_injective
  obtain ⟨D₀,hD,hseed⟩ := seed_fg s
  obtain ⟨U,Y,hu,hd,hy,hm⟩ := optimum (action s) hD
  have hb : Banded (action s) U := band_basis hr' hu hd hy hm
  obtain ⟨m,hpos,hsep⟩ := hb.separated hr' hu (he.escapes s)
  refine ⟨cyclicCover χ m,Subgroup.finiteIndex_iff.mpr ?_,
    power_hnn hr' hu hd hy hm hpos (hseed.mono hd) hsep⟩
  rw [cyclicCover_index χ s.surjective]
  exact hpos.ne'

end Parafree.Coherence
