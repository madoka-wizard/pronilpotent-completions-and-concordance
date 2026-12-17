module

public import Parafree.GeneralABC
import Lean.Elab.Tactic.Omega

/-!
# Two-sided intervals in the kernel of the character
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {α : G ≃* G} {U V H D₀ : Subgroup G} {x : G} {Y : Finset G} {m n : ℕ}

def twoBand (α : G ≃* G) (U V : Subgroup G) (n : ℕ) :=
  band α U n ⊔ band α.symm V n

theorem twoBand_swap (α : G ≃* G) (U V : Subgroup G) (n : ℕ) :
    twoBand α.symm V U n = twoBand α U V n := by
  rw [twoBand,twoBand,MulEquiv.symm_symm,sup_comm]

theorem twoBand_mono (α : G ≃* G) (U V : Subgroup G) : Monotone (twoBand α U V) :=
  fun _ _ h => sup_le_sup (band_mono _ _ h) (band_mono _ _ h)

theorem twoBand_left : U ≤ twoBand α U V n := band_initial.trans le_sup_left

theorem twoBand_right : V ≤ twoBand α U V n := band_initial.trans le_sup_right

theorem attain_finite {L : ℕ → Subgroup G} (h : Monotone L)
    (ht : ∀ x : G, ∃ n, x ∈ L n) (hu : U.FG) : ∃ n, U ≤ L n := by
  classical
  obtain ⟨S,hS⟩ := hu
  subst U
  induction S using Finset.induction_on with
  | empty => exact ⟨0,(Subgroup.closure_le _).mpr (by simp)⟩
  | @insert a S _ ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := ht a
    refine ⟨max n m,(Subgroup.closure_le _).mpr ?_⟩
    rw [Finset.coe_insert]
    exact Set.insert_subset (h (le_max_right n m) hm)
      (fun x hx => h (le_max_left n m) (hn (Subgroup.subset_closure hx)))

theorem twoBand_covers (hd : D₀ ≤ U) (hv : D₀ ≤ V)
    (hseed : ∀ J : Subgroup G, (∀ b ∈ D₀, ∀ n : ℤ, (α ^ n) b ∈ J) → J = ⊤)
    (x : G) : ∃ n, x ∈ twoBand α U V n := by
  let L := twoBand α U V
  have hm := twoBand_mono α U V
  let J : Subgroup G :=
    { carrier := {y | ∃ n, y ∈ L n}
      one_mem' := ⟨0,(L 0).one_mem⟩
      inv_mem' := fun {y} ⟨n,hn⟩ => ⟨n,(L n).inv_mem hn⟩
      mul_mem' := fun {y z} ⟨n,hn⟩ ⟨m,hz⟩ => ⟨max n m,(L _).mul_mem
        (hm (le_max_left _ _) hn) (hm (le_max_right _ _) hz)⟩ }
  have he : J = ⊤ := by
    apply hseed
    intro b hb k
    cases k with
    | ofNat i =>
      rw [Int.ofNat_eq_natCast,zpow_natCast]
      exact ⟨i,(show band α U i ≤ L i from le_sup_left) (pow_in_band (hd hb) α i)⟩
    | negSucc i =>
      rw [zpow_negSucc,← inv_pow]
      exact ⟨i+1,(show band α.symm V (i+1) ≤ L (i+1) from le_sup_right)
        (pow_in_band (hv hb) α.symm (i+1))⟩
  exact show x ∈ J from he.symm ▸ Subgroup.mem_top x

theorem band_back (hv : band α.symm V n ≤ H) (h : ∀ b ∈ V, α b ∈ H) :
    ∀ x ∈ band α.symm V n, α x ∈ H := by
  change band α.symm V n ≤ H.comap α.toMonoidHom
  induction n with
  | zero => exact fun _ hx => h _ hx
  | succ n ih =>
    have hh : band α.symm V n ≤ H := le_step.trans hv
    apply step_le (ih hh)
    intro x hx
    change α (α.symm x) ∈ H
    rw [α.apply_symm_apply]
    exact hh hx

end Parafree.Coherence

/-!
## Attaining both relative minima on a common interval
-/

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {α : G ≃* G} {U V H D₀ : Subgroup G} {x : G} {Y : Finset G} {m n : ℕ}

theorem twoBand_generates (hy : Generates U (step α U) Y)
    (hv : step α V ≤ twoBand α U V n) :
    ∃ B : Finset G, B.card = Y.card ∧
      Generates (twoBand α U V n) (step α (twoBand α U V n)) B := by
  obtain ⟨B,hc,hB⟩ := shifted_set hy n
  have hl : band α U n ≤ twoBand α U V n := le_sup_left
  refine ⟨B,hc,le_step,fun _ hx => step_mono hl (hB.mem hx),?_⟩
  intro L hL hS
  have hu : step α (band α U n) ≤ L := hB.least (hl.trans hL) hS
  have hw : band α.symm V n ≤ L := le_sup_right.trans hL
  have hb : ∀ b ∈ band α.symm V n, α b ∈ L :=
    band_back hw (fun _ hx => hL (hv (step_in _ hx)))
  apply step_le hL
  change twoBand α U V n ≤ L.comap α.toMonoidHom
  exact sup_le (fun _ hx => hu (step_in α hx)) (fun _ hx => hb _ hx)

/-- Both directions can be optimized at once. The seed must generate
under all translates, which is essential in the exhaustion argument. -/
theorem symmetric_optimum (α : G ≃* G) (hD : D₀.FG)
    (hs : ∀ J : Subgroup G, (∀ b ∈ D₀, ∀ n : ℤ, (α ^ n) b ∈ J) → J = ⊤) :
    ∃ (H : Subgroup G) (Y Z : Finset G), H.FG ∧ D₀ ≤ H ∧
      Generates H (step α H) Y ∧ Optimum α D₀ Y.card ∧
      Generates H (step α.symm H) Z ∧ Optimum α.symm D₀ Z.card := by
  obtain ⟨U,P,hu,hd,hP,hp⟩ := optimum α hD
  obtain ⟨V,Q,hv,he,hQ,hq⟩ := optimum α.symm hD
  have hfg := (step_fg α hv).sup (step_fg α.symm hu)
  obtain ⟨n,hn⟩ := attain_finite (twoBand_mono α U V) (twoBand_covers hd he hs) hfg
  obtain ⟨Y,hY,hy⟩ := twoBand_generates hP (le_sup_left.trans hn)
  have hk : step α.symm U ≤ twoBand α.symm V U n := by
    rw [twoBand_swap]
    exact le_sup_right.trans hn
  obtain ⟨Z,hZ,hz⟩ := twoBand_generates hQ hk
  rw [twoBand_swap] at hz
  exact ⟨twoBand α U V n,Y,Z,(band_fg hu α n).sup (band_fg hv α.symm n),
    hd.trans twoBand_left,hy,hY.symm ▸ hp,hz,hZ.symm ▸ hq⟩

end Parafree.Coherence

/-!
## Transport of the opposite free factor to the other end of the band
-/

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {α : G ≃* G} {U V H D₀ : Subgroup G} {x : G} {Y : Finset G} {m n : ℕ}

theorem band_le (h : ∀ i ≤ n, ∀ b ∈ U, (α ^ i) b ∈ H) : band α U n ≤ H := by
  induction n generalizing H with
  | zero => exact fun b hb => h 0 le_rfl b hb
  | succ n ih =>
    have hh : band α U n ≤ H := ih fun i hi => h i (by omega)
    apply step_le hh
    change band α U n ≤ H.comap α.toMonoidHom
    apply ih
    intro i hi b hb
    change α ((α ^ i) b) ∈ H
    rw [← MulAut.mul_apply,← pow_succ']
    exact h (i+1) (by omega) b hb


theorem pow_in_band_le (hx : x ∈ U) (α : G ≃* G) (hm : m ≤ n) :
    (α ^ m) x ∈ band α U n := band_mono α U hm (pow_in_band hx _ _)

theorem flip_power (α : G ≃* G) (hi : m ≤ n) :
    (α ^ n) * (α.symm ^ m) = α ^ (n-m) := by
  change (α ^ n) * (α⁻¹ ^ m) = _
  rw [inv_pow,← pow_sub _ hi]

theorem band_flip (α : G ≃* G) (U : Subgroup G) (n : ℕ) :
    (band α.symm U n).map (α ^ n).toMonoidHom = band α U n := by
  apply le_antisymm
  · apply Subgroup.map_le_iff_le_comap.mpr
    apply band_le
    intro i hi b hb
    change (α ^ n) ((α.symm ^ i) b) ∈ band α U n
    rw [← MulAut.mul_apply,flip_power _ hi]
    exact pow_in_band_le hb _ (Nat.sub_le _ _)
  apply band_le
  intro i hi b hb
  refine Subgroup.mem_map.mpr ⟨(α.symm ^ (n-i)) b,pow_in_band_le hb _ (Nat.sub_le _ _),?_⟩
  change (α ^ n) ((α.symm ^ (n-i)) b) = _
  rw [← MulAut.mul_apply,flip_power _ (Nat.sub_le _ _),Nat.sub_sub_self hi]

theorem opposite_complement [IsFreeGroup G] (hr : ResiduallyP G 2)
    (hu : U.FG) (hd : D₀ ≤ U) (hy : Generates U (step α.symm U) Y)
    (hm : Optimum α.symm D₀ Y.card) (n : ℕ) :
    Nonempty (Complement ((U.map (α^n).toMonoidHom).subgroupOf (band α U n))) := by
  obtain ⟨S,hS,hg,he,_⟩ := band_basis hr hu hd hy hm n
  have h₁ := hg.translate (α^n)
  have h₂ := he.translate (α^n)
  rw [band_flip] at h₁ h₂
  exact complement_of_relative h₁ (hS.image _) h₂

end Parafree.Coherence

/-!
## Both associated subgroups can be chosen to be free factors
-/

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {χ : G →* Multiplicative ℤ} {s : Splitting χ} {U : Subgroup χ.ker}
    {X : Type u} [Group X] {f : χ.ker → X} {a d : X} {m : ℕ} {Y : Finset χ.ker}
    {D₀ : Subgroup χ.ker}

structure Twin (G : Type u) [Group G] where
  P : SplitHNN G
  other : Complement P.β.range

def HasTwinCover (G : Type u) [Group G] : Prop :=
  ∃ J : Subgroup G, J.FiniteIndex ∧ Nonempty (Twin J)

variable [IsFreeGroup χ.ker] {V : Subgroup χ.ker} {Z : Finset χ.ker}

/-- Retain the maps of the base and of both edge inclusions in the cyclic cover. -/
theorem power_twin_marked (hr : ResiduallyP χ.ker 2)
    (hu : U.FG) (hd : D₀ ≤ U) (hy : Generates U (step (action s) U) Y)
    (hm : Optimum (action s) D₀ Y.card) (hz : Generates U (step (action s).symm U) Z)
    (hn : Optimum (action s).symm D₀ Z.card) (hpos : 0 < m) (hs : Seed s U)
    (hsep : ∀ g ∈ band (action s) U m, ∀ x ∈ U,
      g * (action s ^ m) x * g⁻¹ ∈ U → x = 1) :
    ∃ T : Twin (cyclicCover χ m), T.P.t = s.liftPower m ∧
      T.P.i.range = (baseMap s U m).range ∧
      ∀ a : T.P.A, ∃ x ∈ U, T.P.i a.val = intoCover χ m x ∧
        T.P.i (T.P.β a) = intoCover χ m ((action s ^ m) x) := by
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
  have hw : β.range = (U.map (action s ^ m).toMonoidHom).subgroupOf V := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact Subgroup.mem_map.mpr ⟨u.val.val,u.property,rfl⟩
    intro hx
    obtain ⟨b,hb,he⟩ := Subgroup.mem_map.mp (show x.val ∈ U.map (action s ^ m).toMonoidHom from hx)
    exact ⟨⟨⟨b,huv hb⟩,hb⟩,Subtype.ext he⟩
  have hh : Nonempty (Complement β.range) := by
    rw [hw]
    exact opposite_complement hr hu hd hz hn m
  obtain ⟨c'⟩ := hh
  refine ⟨⟨{
    B := V, A := A, fgA := ha, comp := c, β := β, mono := ?_, separated := ?_,
    i := baseMap s U m, inj := ?_, t := s.liftPower m, rel := ?_, gen := hs.covers hpos,
    univ := ?_ },c'⟩,rfl,rfl,fun a => ⟨a.val.val,a.property,rfl,rfl⟩⟩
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

theorem power_twin (hr : ResiduallyP χ.ker 2)
    (hu : U.FG) (hd : D₀ ≤ U) (hy : Generates U (step (action s) U) Y)
    (hm : Optimum (action s) D₀ Y.card) (hz : Generates U (step (action s).symm U) Z)
    (hn : Optimum (action s).symm D₀ Z.card) (hpos : 0 < m) (hs : Seed s U)
    (hsep : ∀ g ∈ band (action s) U m, ∀ x ∈ U,
      g * (action s ^ m) x * g⁻¹ ∈ U → x = 1) :
    Nonempty (Twin (cyclicCover χ m)) := by
  obtain ⟨T,_⟩ := power_twin_marked hr hu hd hy hm hz hn hpos hs hsep
  exact ⟨T⟩

theorem twin_cover [Group.FG G] (s : Splitting χ)
    (hr : ResiduallyP G 2) (he : Height.Restricted χ) : HasTwinCover G := by
  have hr' := Almost.on_subgroup hr χ.ker.subtype_injective
  obtain ⟨D₀,hD,hseed⟩ := seed_fg s
  obtain ⟨U,Y,Z,hu,hd,hy,hm,hz,hn⟩ := symmetric_optimum (action s) hD hseed
  have hb : Banded (action s) U := band_basis hr' hu hd hy hm
  obtain ⟨m,hpos,hsep⟩ := hb.separated hr' hu (he.escapes s)
  refine ⟨cyclicCover χ m,Subgroup.finiteIndex_iff.mpr ?_,
    power_twin hr' hu hd hy hm hz hn hpos (hseed.mono hd) hsep⟩
  rw [cyclicCover_index χ s.surjective]
  exact hpos.ne'

end Parafree.Coherence
