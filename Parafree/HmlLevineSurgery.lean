module

public import Parafree.HmlTheoremE
public import Parafree.HmlLinkImage
public import Parafree.HmlDecision
public import Parafree.HmlBarMap
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Finite contractible systems from normal generators
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised

open Acyclic

variable {F G B V : Type} [Group F] [Group G] [Group B] [Group V] {t : Theory}
  {j : F →* G} {m : ℕ}

/-- A finite generating set is a solution of a system with constants in the normal
generating family. Projecting each right hand side away from the constants kills
the entire word, before abelianization. -/
theorem normal_system [Group.FG G] {C : Type} {c : C → G}
    (hn : Subgroup.normalClosure (Set.range c) = ⊤) :
    ∃ (S : Finset G) (w : S → Word C S), Subgroup.closure (S : Set G) = ⊤ ∧
      Contractible w ∧ Solves c w (Subtype.val : S → G) := by
  obtain ⟨S,hS⟩ := Group.fg_def.mp (inferInstance : Group.FG G)
  let f := evaluate c (Subtype.val : S → G)
  have he : Subgroup.closure (S : Set G) ≤ f.range := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact ⟨FreeGroup.of (Sum.inr (⟨x,hx⟩ : S)),eval_var _ _ _⟩
  have hf : Function.Surjective f :=
    fun x => he ((show (⊤ : Subgroup G) ≤ _ from hS.ge) (Subgroup.mem_top x))
  let K := (dropConstants C S).ker
  have : (K.map f).Normal := Subgroup.Normal.map inferInstance f hf
  have hk : Subgroup.normalClosure (Set.range c) ≤ K.map f := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact ⟨FreeGroup.of (Sum.inl i),eval_const _ _ _,eval_const _ _ _⟩
  rw [hn] at hk
  have hw (s : S) : ∃ w ∈ K, f w = s.val := hk (Subgroup.mem_top _)
  choose w hw₁ hw₂ using hw
  exact ⟨S,w,hS,hw₁,fun s => (hw₂ s).symm⟩

theorem Stable.normal_generators [Group.FG G] {C : Type} {c : C → G}
    (hn : Subgroup.normalClosure (Set.range c) = ⊤) {K : Subgroup B} (hk : Stable t K)
    {e : G →* B} (he : ∀ i, e (c i) ∈ K) : ∀ g, e g ∈ K := by
  obtain ⟨S,w,hS,hw,hy⟩ := normal_system hn
  have hs : Subgroup.closure (S : Set G) ≤ K.comap e := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact hk (e ∘ c) he w (hw.admissible _) _ (hy.map e) ⟨x,hx⟩
  rw [hS] at hs
  exact fun g => hs (Subgroup.mem_top g)

theorem Closed.normal_ext [Group.FG G] {C : Type} {c : C → G}
    (hn : Subgroup.normalClosure (Set.range c) = ⊤) (hc : Closed t B)
    {u v : G →* B} (huv : ∀ i, u (c i) = v (c i)) : u = v := by
  obtain ⟨S,w,hS,hw,hy⟩ := normal_system hn
  have hu := hy.map u
  rw [show u ∘ c = v ∘ c from funext huv] at hu
  have he := (hc (v ∘ c) w (hw.admissible _)).unique hu (hy.map v)
  have hs : Subgroup.closure (S : Set G) ≤ u.eqLocus v := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact congrFun he (⟨x,hx⟩ : S)
  rw [hS] at hs
  exact MonoidHom.ext fun g => hs (Subgroup.mem_top g)

end Parafree.Pro.Homology.Revised

end

/-!
## Preservation of both closures along the meridian homomorphism
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised

open Acyclic

variable {F G B V : Type} [Group F] [Group G] [Group B] [Group V] {t : Theory}
  {j : F →* G} {m : ℕ}

theorem Universal.along [Group.FG G] {b : F →* B} (hb : Universal t b)
    (h : Orr.Stages j) (hn : Subgroup.normalClosure (Set.range j) = ⊤)
    {p : B →* Completion F} (hp : p.comp b = unit F) (hi : Function.Injective p) :
    ∃ u : G →* B, u.comp j = b ∧ p.comp u = Orr.linkMap h ∧
      u.ker = residual G ∧ Universal t u := by
  have hs : Stable t p.range := stable_range (closed_completion t _) hb.1 p
  have he : ∀ a, Orr.linkMap h (j a) ∈ p.range :=
    fun a => ⟨b a,(DFunLike.congr_fun hp a).trans (Orr.link_meridian h a).symm⟩
  let r := (Orr.linkMap h).codRestrict p.range (hs.normal_generators hn he)
  let v : B ≃* p.range := MulEquiv.ofBijective p.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h),p.rangeRestrict_surjective⟩
  let u := v.symm.toMonoidHom.comp r
  have hu : p.comp u = Orr.linkMap h :=
    MonoidHom.ext fun x => congrArg Subtype.val (v.apply_symm_apply (r x))
  have hm : u.comp j = b := by
    apply MonoidHom.ext
    intro x
    apply hi
    exact (DFunLike.congr_fun hu (j x)).trans
      ((Orr.link_meridian h x).trans (DFunLike.congr_fun hp x).symm)
  refine ⟨u,hm,hu,?_,hb.1,?_⟩
  · rw [residual,← Orr.link_kernel h,← hu]
    ext x
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.comp_apply p,map_eq_one_iff _ hi]
  intro T _ hc f
  obtain ⟨k,hk,hk'⟩ := hb.2 T hc (f.comp j)
  refine ⟨k,hc.normal_ext hn ?_,fun z hz => hk' z ?_⟩
  · intro i
    exact DFunLike.congr_fun (show (k.comp u).comp j = f.comp j by
      rw [MonoidHom.comp_assoc,hm,hk]) i
  change z.comp b = f.comp j
  change z.comp u = f at hz
  rw [← hm,← MonoidHom.comp_assoc,hz]

theorem Universal.descend {u : G →* B} (hu : Universal t u)
    {N : Subgroup G} [N.Normal] (hk : N ≤ u.ker) :
    Universal t (QuotientGroup.lift N u hk) := by
  refine ⟨hu.1,?_⟩
  intro T _ hc f
  obtain ⟨k,hk₁,hk₂⟩ := hu.2 T hc (f.comp (QuotientGroup.mk' N))
  refine ⟨k,?_,fun z hz => hk₂ z ?_⟩
  · apply MonoidHom.ext
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N x
    exact DFunLike.congr_fun hk₁ g
  exact MonoidHom.ext fun g => DFunLike.congr_fun hz (QuotientGroup.mk' N g)

theorem Universal.through [Group.FG G] {b : F →* B} (hb : Universal t b)
    (h : Orr.Stages j) (hn : Subgroup.normalClosure (Set.range j) = ⊤)
    {p : B →* Completion F} (hp : p.comp b = unit F) (hi : Function.Injective p) :
    ∃ v : red G →* B, Function.Injective v ∧
      v.comp ((reduceGroup G).comp j) = b ∧
      p.comp (v.comp (reduceGroup G)) = Orr.linkMap h ∧
      Universal t (v.comp (reduceGroup G)) ∧ Universal t v := by
  obtain ⟨u,hm,he,hk,hu⟩ := hb.along h hn hp hi
  let v := QuotientGroup.lift (residual G) u hk.ge
  have hv : v.comp (reduceGroup G) = u := rfl
  refine ⟨v,?_,?_,by rw [hv,he],by rw [hv]; exact hu,hu.descend hk.ge⟩
  · apply (injective_iff_map_eq_one v).mpr
    intro x hx
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (residual G) x
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [← hk]
    exact hx
  rw [← MonoidHom.comp_assoc,hv,hm]

end Parafree.Pro.Homology.Revised

end

/-!
## Meridian coefficients and the quotient by all longitudes
-/

noncomputable section

namespace Parafree.Pro.Homology.Orr.Wirtinger

open Acyclic Revised CategoryTheory CategoryTheory.Limits

variable {α β B : Type} [Group B] {t : Theory} (D : Wirtinger α β)

/-- The group given by killing the preferred longitudes. -/
def fillingKernel : Subgroup D.GroupOf := Subgroup.normalClosure (Set.range D.longitude)

instance normal_filling : D.fillingKernel.Normal := by unfold fillingKernel; infer_instance

abbrev Filling := D.GroupOf ⧸ D.fillingKernel

abbrev fill : D.GroupOf →* D.Filling := QuotientGroup.mk' D.fillingKernel

theorem fill_l (i : α) : D.fill (D.longitude i) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i,rfl⟩)

theorem full_meridians : Full D.m := by
  intro x
  obtain ⟨y,hy⟩ := D.stage_surjective 1 (quot D.GroupOf 1 x)
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral (FreeGroup α) 1) y
  have he : quot D.GroupOf 1 (D.m a) = quot D.GroupOf 1 x := hy
  have hk : (quot D.GroupOf 1).ker ≤
      (Abelianization.of : D.GroupOf →* Abelianization D.GroupOf).ker := by
    rw [quot,QuotientGroup.ker_mk']
    exact lowerCentral_le_ker _ (Subgroup.lowerCentralSeries_one_eq_bot_iff.mpr inferInstance)
  exact ⟨a,eq_on_fibers hk he⟩

variable [LinearOrder α] [Finite α]

theorem filling_le (h : D.Vanishing) : D.fillingKernel ≤ Revised.residual D.GroupOf := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨i,rfl⟩
  exact D.vanishing_iff.mp h i

def after (h : D.Vanishing) : D.Filling →* red D.GroupOf :=
  QuotientGroup.lift D.fillingKernel (reduceGroup D.GroupOf) (by
    rw [reduceGroup,QuotientGroup.ker_mk']
    exact D.filling_le h)

theorem after_fill (h : D.Vanishing) :
    (D.after h).comp D.fill = reduceGroup D.GroupOf := rfl

theorem vanishing_of_fill {b : FreeGroup α →* B} (hb : Universal t b) (v : D.Filling →* B)
    (hv : v.comp (D.fill.comp D.m) = b) : D.Vanishing := by
  let _ := Fintype.ofFinite α
  have hg : Genus (FreeGroup α) (Fintype.card α) :=
    stage_equiv (FreeGroup.freeGroupCongr (Fintype.equivFin α))
  obtain ⟨p,hp,_⟩ := hb.2 _ (closed_completion t (FreeGroup α)) (unit (FreeGroup α))
  have he : ((p.comp v).comp D.fill).comp D.m = unit (FreeGroup α) := by
    rw [MonoidHom.comp_assoc,MonoidHom.comp_assoc,hv,hp]
  have hk := (inherited_genus hg D.full_meridians
    (e := (p.comp v).comp D.fill) (fun x => DFunLike.congr_fun he x)).2
  rw [D.vanishing_iff,← hk]
  intro i
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,D.fill_l,map_one]

variable [Finite β]

theorem coefficient_maps (h : D.Vanishing) {b : FreeGroup α →* B} (hb : Universal t b) :
    ∃ v : red D.GroupOf →* B, Function.Injective v ∧
      v.comp ((reduceGroup D.GroupOf).comp D.m) = b ∧
      Universal t (v.comp (reduceGroup D.GroupOf)) ∧ Universal t v ∧
      Universal t (v.comp (D.after h)) ∧
      inducedH (D.after h) 3 = 0 ∧ inducedH (v.comp (D.after h)) 3 = 0 := by
  obtain ⟨⟨p,⟨hp,hi⟩,_⟩,hz⟩ := (corollaryE1_groups α t).2 B b hb
  obtain ⟨v,hv,he,_,hg,hu⟩ := hb.through (D.nilIso h) D.normally hp hi
  refine ⟨v,hv,he,hg,hu,?_,?_,(hz 3 (by decide)).eq_of_tgt _ _⟩
  · have hm : D.fillingKernel ≤ (v.comp (reduceGroup D.GroupOf)).ker := by
      intro x hx
      have hx' : reduceGroup D.GroupOf x = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (D.filling_le h hx)
      rw [MonoidHom.mem_ker,MonoidHom.comp_apply,hx',map_one]
    have hv' : v.comp (D.after h) =
        QuotientGroup.lift D.fillingKernel (v.comp (reduceGroup D.GroupOf)) hm := by
      apply MonoidHom.ext
      intro x
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective D.fillingKernel x
      rfl
    rw [hv']
    exact hg.descend hm
  let _ := Fintype.ofFinite α
  have ht := D.genus_of_vanishing h _ (Fintype.equivFin α)
  exact (parafree_homology ht.parafree 3 (by decide)).eq_of_tgt _ _

/-- Both directions of the group-theoretic criterion, with every class in degree
three of the longitude quotient allowed in place of its fundamental class. -/
theorem criterion {b : FreeGroup α →* B} (hb : Universal t b) :
    D.Vanishing ↔ ∃ z : D.Filling →* B, z.comp (D.fill.comp D.m) = b ∧
      inducedH z 3 = 0 := by
  constructor
  · intro h
    obtain ⟨v,_,he,_,_,_,_,hz⟩ := D.coefficient_maps h hb
    exact ⟨v.comp (D.after h),he,hz⟩
  rintro ⟨z,hz,_⟩
  exact D.vanishing_of_fill hb z hz

end Parafree.Pro.Homology.Orr.Wirtinger

namespace Parafree.Pro.Homology.Orr.Diagram

open Revised

variable {m : ℕ} (D : Diagram (Fin m))

theorem decideLevine {B : Type} [Group B] {b : FreeGroup (Fin m) →* B}
    (hb : AlgebraicClosure b) : D.decideMilnor = true ↔
      ∃ z : D.presentation.Filling →* B,
        z.comp (D.presentation.fill.comp D.presentation.m) = b ∧ inducedH z 3 = 0 := by
  rw [D.decideMilnor_spec]
  exact D.presentation.criterion hb

end Parafree.Pro.Homology.Orr.Diagram

end
