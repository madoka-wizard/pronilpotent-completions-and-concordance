module

public import Parafree.HmlDescent
public import Parafree.CoherentKernel
public import Parafree.HmlPrimeCover
public import Mathlib.RepresentationTheory.FiniteIndex
public import Parafree.HmlTheoremD
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Finite projective dimension along the integral characters of a tower
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Genus

open CategoryTheory Relative Bounds
open scoped MonoidAlgebra

universe u

variable {G : Type u} [Group G] {K H : Subgroup G} (k : Type u) [CommRing k]

def BoundedIdeal (K : Subgroup G) : Prop :=
  ∃ n : ℕ, HasProjectiveDimensionLT (asRep k G (ideal k K)) (n+1)

theorem bounded_free [IsFreeGroup K] : BoundedIdeal k K := by
  let _ := projective_ideal k K
  let _ := projective_rep k G (ideal k K)
  exact ⟨0,inferInstanceAs (HasProjectiveDimensionLT (asRep k G (ideal k K)) 1)⟩

theorem bounded_step (s : Step K H) (h : BoundedIdeal k K) : BoundedIdeal k H := by
  obtain ⟨n,hn⟩ := h
  let _ := projective_rep k G k[G]
  have hb : HasProjectiveDimensionLT (asRep k G (ideal k K × k[G])) (n+1) :=
    (sumShortExact k G (ideal k K) k[G]).hasProjectiveDimensionLT_X₂ (n+1) hn
      (hasProjectiveDimensionLT_of_ge (asRep k G k[G]) 1 (n+1) (by omega))
  have hs := shortExact k G (s.exact k) (s.relation_injective k) (s.present_surjective k)
  exact ⟨n+1,hs.hasProjectiveDimensionLT_X₃ (n+1) hn
    (hasProjectiveDimensionLT_of_ge (asRep k G (ideal k K × k[G])) (n+1) (n+2) (by omega))⟩

theorem bounded_character (χ : H →* Multiplicative ℤ)
    (h : BoundedIdeal k (Splitting.ambientKernel χ)) : BoundedIdeal k H := by
  by_cases hn : ∀ x, χ x = 1
  · have he : Splitting.ambientKernel χ = H := by
      refine le_antisymm (Splitting.ambient_le χ) ?_
      exact fun x hx => Subgroup.mem_map.mpr ⟨⟨x,hx⟩,hn _,rfl⟩
    rwa [he] at h
  obtain ⟨φ,⟨s⟩,he⟩ := Coherence.normalize χ hn
  apply bounded_step k s.step
  unfold Splitting.ambientKernel at *
  rwa [he]

/-- At each step the smaller subgroup may be infinitely generated. -/
theorem bounded_family {ι : Type} (f : ι → H →* Multiplicative ℤ) (S : Finset ι)
    (hK : K ≤ H) (h : ∀ x : H, x.val ∈ K ↔ ∀ i ∈ S, f i x = 1)
    (hb : BoundedIdeal k K) : BoundedIdeal k H := by
  classical
  induction S using Finset.induction_on generalizing H with
  | empty =>
    have he : H = K := le_antisymm (fun x hx =>
      (h ⟨x,hx⟩).mpr (by simp)) hK
    rwa [he]
  | @insert i S hi ih =>
    let J := Splitting.ambientKernel (f i)
    let e := Subgroup.inclusion (Splitting.ambient_le (f i))
    have hj : K ≤ J := fun x hx => Subgroup.mem_map.mpr
      ⟨⟨x,hK hx⟩,(h ⟨x,hK hx⟩).mp hx i (Finset.mem_insert_self _ _),rfl⟩
    apply bounded_character k (f i)
    apply ih (fun j => (f j).comp e) hj
    intro x
    have hi' : f i (e x) = 1 := by
      obtain ⟨v,hv,he⟩ := Subgroup.mem_map.mp x.property
      exact (show v = e x from Subtype.ext he) ▸ (show f i v = 1 from hv)
    change (e x).val ∈ K ↔ ∀ j ∈ S, f j (e x) = 1
    rw [h,Finset.forall_mem_insert,hi',eq_self,true_and]

theorem bounded_trivial (h : BoundedIdeal k (⊤ : Subgroup G)) :
    ∃ n : ℕ, HasProjectiveDimensionLT (Rep.trivial k G k) (n+1) := by
  obtain ⟨n,hn⟩ := h
  let I := ideal k (⊤ : Subgroup G)
  let _ := projective_rep k G k[G]
  have he : Function.Exact I.subtype I.mkQ := by
    intro x
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,fun ⟨y,hy⟩ => hy ▸ y.property⟩
  have ht := shortExact k G he I.injective_subtype I.mkQ_surjective
  have hd : HasProjectiveDimensionLT (asRep k G (Perm k (⊤ : Subgroup G))) (n+2) :=
    (ht.hasProjectiveDimensionLT_X₃_iff n (show Projective (asRep k G k[G]) from inferInstance)).mpr hn
  let U : Subgroup G := ⊤
  obtain ⟨i,r,hir⟩ := split_coprime k U U (by simp [U])
  have hp : HasProjectiveDimensionLT (asRep k G (Perm k U × Perm k U)) (n+2) :=
    (sumShortExact k G (Perm k U) (Perm k U)).hasProjectiveDimensionLT_X₂ (n+2) hd hd
  have hb := (repRetract k G hir).hasProjectiveDimensionLT (n+2)
  exact ⟨n+1,(baseIso k G).symm.retract.hasProjectiveDimensionLT (n+2)⟩

end Parafree.Pro.Homology.Revised.Genus

end

/-!
## Finite cohomological dimension without a second prime
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Genus

open CategoryTheory Fractions

variable {G H : Type} [Group G] [Group H] {p r : ℕ}
variable [Group.FG G] (d : Data G p r)

include d

theorem Data.free_core [Nontrivial G] :
    ∃ n : ℕ, IsFreeGroup (coreAt G p n) := by
  obtain ⟨U,hu,⟨a,ha⟩,χ,_,hf⟩ := d.cover
  let _ : U.FiniteIndex := Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a d.prime.ne_zero)
  have hq : IsPGroup p (G ⧸ U) := IsPGroup.of_card (n := a) (U.index_eq_card.symm.trans ha)
  obtain ⟨i,hi⟩ := pSeries_le_ker d.prime hq (QuotientGroup.mk' U)
  rw [QuotientGroup.ker_mk'] at hi
  let f := χ.comp (Subgroup.inclusion hi)
  have hk : coreAt G p (i+1) ≤ Splitting.ambientKernel χ := by
    rintro x ⟨y,hy,rfl⟩
    apply (Splitting.mem_ambient χ (Subgroup.inclusion hi y)).mpr
    apply Multiplicative.toAdd.injective
    change (f y).toAdd = 0
    rw [← abHomEquiv_apply f y]
    exact int_character_zero_of_rationalKernel hy _
  let _ : IsFreeGroup (Splitting.ambientKernel χ) :=
    IsFreeGroup.ofMulEquiv (Splitting.ambientEquiv χ)
  exact ⟨i+1,IsFreeGroup.ofMulEquiv
    (MonoidHom.ofInjective (Subgroup.inclusion_injective hk)).symm⟩

theorem Data.finite_pd [Nontrivial G] (k : Type) [CommRing k] :
    ∃ n : ℕ, HasProjectiveDimensionLT (Rep.trivial k G k) (n+1) := by
  obtain ⟨T,ht,he⟩ := d.tower
  have hal (i : ℕ) : coreAt G p i ≤ pSeries G p i := by
    rw [← he,← ht]
    exact T.le i
  have hu (n : ℕ) (hb : BoundedIdeal k (coreAt G p n)) :
      BoundedIdeal k (⊤ : Subgroup G) := by
    induction n with
    | zero => exact hb
    | succ i ih =>
      let N := coreAt G p i
      let U := pSeries G p i
      obtain ⟨e⟩ := d.rational_quotient i
      let g := e.toMonoidHom.comp ((QuotientGroup.mk' (rationalKernel U)).comp
        (Subgroup.inclusion (hal i)))
      let f (j : Fin (bettiOne U)) : N →* Multiplicative ℤ :=
        MonoidHom.mk' (fun x => Multiplicative.ofAdd ((g x).toAdd j)) (by
          intro x y
          rw [map_mul]
          rfl)
      apply ih
      apply bounded_family k f Finset.univ (coreAt_antitone p (Nat.le_succ i)) _ hb
      intro x
      rw [mem_coreAt (hal i x.property)]
      have hz : (Subgroup.inclusion (hal i) x) ∈ rationalKernel U ↔ g x = 1 := by
        change _ ↔ e (QuotientGroup.mk' (rationalKernel U) _) = 1
        rw [map_eq_one_iff _ e.injective]
        exact (QuotientGroup.eq_one_iff _).symm
      refine hz.trans ?_
      constructor
      · intro hx j _
        change Multiplicative.ofAdd ((g x).toAdd j) = 1
        rw [hx]
        rfl
      intro hx
      exact Multiplicative.toAdd.injective (funext fun j =>
        congrArg Multiplicative.toAdd (hx j (Finset.mem_univ _)))
  obtain ⟨n,hf⟩ := d.free_core
  exact bounded_trivial k (hu n (bounded_free k))

end Parafree.Pro.Homology.Revised.Genus

end

/-!
## Finite-index descent of finite projective dimension
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Genus

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Bounds

universe u

variable {G k : Type u} [Group G] [CommRing k] (U : Subgroup G) [U.FiniteIndex]

/-- Over a subgroup of finite index a projective over the ambient group is
relatively injective. This uses the adjunction in the opposite direction. -/
theorem extend_projective {A B W : Rep.{u} k G} [Projective W]
    (i : A ⟶ B) (r : Rep.res U.subtype B ⟶ Rep.res U.subtype A)
    (hr : Rep.resMap U.subtype i ≫ r = 𝟙 _) (f : A ⟶ W) :
    ∃ F : B ⟶ W, i ≫ F = f := by
  classical
  obtain ⟨q,hq⟩ := induced_epi W U
  let L := Rep.resFunctor.{u} (k := k) U.subtype
  let adj := Rep.resIndAdjunction.{u} k U
  let V := L.obj W
  let g : A ⟶ (Rep.indFunctor k U.subtype).obj V := f ≫ Projective.factorThru (𝟙 W) q
  let a := (adj.homEquiv A V).symm g
  let b := adj.homEquiv B V (r ≫ a)
  have he : i ≫ b = g := by
    change i ≫ adj.homEquiv B V (r ≫ a) = g
    rw [← adj.homEquiv_naturality_left,← assoc]
    change adj.homEquiv A V ((Rep.resMap U.subtype i ≫ r) ≫ a) = g
    rw [hr,id_comp]
    exact (adj.homEquiv A V).apply_symm_apply g
  refine ⟨b ≫ q,?_⟩
  rw [← assoc,he]
  change (f ≫ Projective.factorThru (𝟙 W) q) ≫ q = f
  rw [assoc,Projective.factorThru_comp,comp_id]

theorem descend_step {S : ShortComplex (Rep.{u} k G)} (hs : S.ShortExact)
    (ha : Projective S.X₁) (hb : Projective S.X₂)
    (hc : Projective (Rep.res U.subtype S.X₃)) : Projective S.X₃ := by
  let T := S.map (Rep.resFunctor U.subtype)
  have hp : Projective T.X₃ := hc
  let e : T.Splitting := ((Rep.shortExact_res _).mpr hs).splittingOfProjective
  obtain ⟨r,hr⟩ := extend_projective U S.f e.r e.f_r (𝟙 _)
  let d := ShortComplex.Splitting.ofExactOfRetraction S hs.exact r hr hs.epi_g
  exact (show Retract S.X₃ S.X₂ from ⟨d.s,S.g,d.s_g⟩).projective

/-- If the ambient dimension is finite it is bounded by the dimension of
the restriction to any finite-index subgroup. There is no invertibility
condition on the index. -/
theorem descend_pd (X : Rep.{u} k G) {n m : ℕ}
    (hn : HasProjectiveDimensionLT X (n+1))
    (hm : HasProjectiveDimensionLT (Rep.res U.subtype X) (m+1)) :
    HasProjectiveDimensionLT X (m+1) := by
  induction n generalizing X m with
  | zero => exact hasProjectiveDimensionLT_of_ge X 1 _ (by omega)
  | succ n ih =>
    let f := Projective.π X
    let S := ShortComplex.mk _ _ (kernel.condition f)
    have hs : S.ShortExact := { exact := ShortComplex.exact_kernel f }
    have hb : Projective S.X₂ := inferInstanceAs (Projective (Projective.over X))
    have h₁ := (hs.hasProjectiveDimensionLT_X₃_iff n hb).mp hn
    let L := Rep.resFunctor.{u} (k := k) U.subtype
    let T := S.map L
    have ht : T.ShortExact := (Rep.shortExact_res _).mpr hs
    have hp : Projective T.X₂ := L.projective_obj S.X₂
    cases m with
    | zero =>
      have h₂ : HasProjectiveDimensionLT T.X₃ 2 :=
        hasProjectiveDimensionLT_of_ge (Rep.res U.subtype X) 1 2 (by decide)
      have h₃ := (ht.hasProjectiveDimensionLT_X₃_iff 0 hp).mp h₂
      have ha := projective_iff_hasProjectiveDimensionLT_one.mpr (ih S.X₁ h₁ h₃)
      exact projective_iff_hasProjectiveDimensionLT_one.mp (descend_step U hs ha hb
        (projective_iff_hasProjectiveDimensionLT_one.mpr hm))
    | succ m =>
      have h₂ := (ht.hasProjectiveDimensionLT_X₃_iff m hp).mp hm
      exact (hs.hasProjectiveDimensionLT_X₃_iff m hb).mpr (ih S.X₁ h₁ h₂)

end Parafree.Pro.Homology.Revised.Genus

end

/-!
## Proposition 7.1 for free pro-p completions
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Genus

open CategoryTheory CategoryTheory.Limits Surface

variable {G H : Type} [Group G] [Group H] {p r : ℕ}

theorem top_cover {χ : G →* Multiplicative ℤ} (h : Function.Surjective χ)
    [IsFreeGroup χ.ker] (p : ℕ) : HasFreeKernelCover G p := by
  let U : Subgroup G := ⊤
  let φ := χ.comp U.subtype
  let j : φ.ker →* χ.ker :=
    (U.subtype.comp φ.ker.subtype).codRestrict χ.ker (fun x => x.property)
  have hj : Function.Injective j := fun _ _ he =>
    Subtype.ext (Subtype.ext (congrArg (fun z : χ.ker => z.val) he))
  exact ⟨U,inferInstance,⟨0,by simp [U]⟩,φ,h.comp Subgroup.topEquiv.surjective,
    IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hj).symm⟩

theorem Data.pd [Group.FG G] [Nontrivial G] (d : Data G p r) (k : Type) [CommRing k] :
    HasProjectiveDimensionLT (Rep.trivial k G k) 3 := by
  obtain ⟨n,hn⟩ := d.finite_pd k
  obtain ⟨U,hu,⟨a,ha⟩,χ,hχ,hf⟩ := d.cover
  let _ : U.FiniteIndex := Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a d.prime.ne_zero)
  exact descend_pd U _ hn (pd_of_covers k (top_cover hχ 2) (top_cover hχ 3))

/-- The basis condition on the pro-p completion, written solely in terms
of its universal mapping property for finite p-groups. -/
def FreeCompletion (G : Type) [Group G] (p : ℕ) : Prop :=
  ∃ (r : ℕ) (x : Fin r → G), ∀ (Q : Type) [Group Q] [Finite Q],
    IsPGroup p Q → UniversalTuple x Q

theorem proposition71_counts [Group.FG G] (hp : p.Prime)
    (hr : ResiduallyP G p) (h : CountsPLifts.{0,0} G p r) :
    ∀ j : ℕ, 2 ≤ j → IsZero (groupHomology (Surface.trivial ℤ G) j) := by
  rcases subsingleton_or_nontrivial G with ht|hn
  · intro j hj
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
    rw [add_comm]
    exact isZero_groupHomology_succ_of_subsingleton _ _
  let d : Data G p r := ⟨hp,h,hr,rank_pos h hr⟩
  have hd := d.pd ℤ
  intro j hj
  by_cases htwo : j = 2
  · subst j
    exact ModuleCat.isZero_iff_subsingleton.mpr
      (d.second (vanishes_of_pd hd _ 3 le_rfl))
  exact vanishes_of_pd hd _ j (by omega)

theorem proposition71 [Group.FG G] (hp : p.Prime)
    (hr : ResiduallyP G p) (h : FreeCompletion G p) :
    ∀ j : ℕ, 2 ≤ j → IsZero (groupHomology (Surface.trivial ℤ G) j) := by
  obtain ⟨r,x,hx⟩ := h
  apply proposition71_counts (r := r) hp hr
  intro D B _ _ _ _ hD hB π hπ f
  exact (hx D hD).card_lifts (hx B hB) π hπ f

end Parafree.Pro.Homology.Revised.Genus

end
