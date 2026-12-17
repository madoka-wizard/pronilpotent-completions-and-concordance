module

public import Parafree.HmlTheoremE
public import Parafree.HmlHowson
public import Mathlib.Tactic.Abel
public import Parafree.HmlBarMap
public import Parafree.HmlLevineSurgery
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Central lifting with torsion-free abelianization and vanishing H₂
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Stallings

open Acyclic

variable {F G B V : Type} [Group F] [Group G] [Group B] [Group V] {t : Theory}
  {j : F →* G} {m : ℕ}

/-- The lifting condition used in the induction on nilpotence class. -/
def Lifts (G : Type) [Group G] : Prop :=
  ∀ {Q V : Type} [Group Q] [Group V] (q : Q →* V), Function.Surjective q →
    q.ker ≤ Subgroup.center Q → ∀ f : G →* V, ∃ F : G →* Q, q.comp F = f

/-- This uses the same defect cocycle as the finite central lift in §7, now
with the entire central kernel as coefficient group. -/
theorem lifts [Module.Free ℤ (Ab G)] [Subsingleton (Surface.second ℤ G)] :
    Lifts G := by
  intro Q V _ _ q hq hc f
  let Z := q.ker
  let _ : CommGroup Z :=
    { __ := Z.toGroup
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hc y.property) x.val) }
  choose s hs using fun x => hq (f x)
  have hm (x y : G) : s x * s y * (s (x*y))⁻¹ ∈ Z := by
    change q _ = 1
    rw [map_mul,map_inv,map_mul,hs,hs,hs,map_mul,mul_inv_cancel]
  let d (x y : G) : Z := ⟨_,hm x y⟩
  have hd (x y : G) : (d x y).val * s (x*y) = s x * s y := inv_mul_cancel_right _ _
  let c (x y : G) := Additive.ofMul (d x y)
  have he (x y z : G) : d x y * d (x*y) z = d y z * d x (y*z) := by
    apply Subtype.ext
    apply mul_right_cancel (b := s (x*y*z))
    rw [Subgroup.coe_mul,Subgroup.coe_mul,mul_assoc (d x y).val,hd,
      ← mul_assoc,hd,mul_assoc (d y z).val,mul_assoc x y z,hd,← mul_assoc (d y z).val,
      ← Subgroup.mem_center_iff.mp (hc (d y z).property) (s x),mul_assoc (s x) (d y z).val,hd,mul_assoc]
  have hc' : Surface.Closed c := by
    intro x y z
    have hh : c x y + c (x*y) z = c y z + c x (y*z) := by
      exact congrArg Additive.ofMul (he x y z)
    calc
      _ = (c y z + c x (y*z)) - (c x y + c (x*y) z) := by abel
      _ = 0 := by rw [hh,sub_self]
  obtain ⟨b,hb⟩ := Central.coboundary hc'
  let a (x : G) := (b x).toMul
  have ha (x y : G) : a x * a y = d x y * a (x*y) := by
    apply Additive.ofMul.injective
    change b x + b y = c x y + b (x*y)
    rw [hb]
    abel
  let F : G →* Q := MonoidHom.mk' (fun x => (a x).val⁻¹ * s x) (by
    intro x y
    have hcent (v : Q) : v * (a y).val⁻¹ = (a y).val⁻¹ * v :=
      Subgroup.mem_center_iff.mp ((Subgroup.center Q).inv_mem (hc (a y).property)) v
    rw [mul_assoc (a x).val⁻¹ (s x),← mul_assoc (s x),hcent,
      mul_assoc (a y).val⁻¹,← mul_assoc,← hd]
    have hm' : (a x).val⁻¹ * (a y).val⁻¹ * (d x y).val = (a (x*y)).val⁻¹ := by
      rw [← mul_inv_rev,Subgroup.mem_center_iff.mp (hc (a x).property) (a y).val,
        ← Subgroup.coe_mul,ha,Subgroup.coe_mul,mul_inv_rev,inv_mul_cancel_right]
    rw [← mul_assoc,hm'])
  refine ⟨F,MonoidHom.ext fun x => ?_⟩
  change q ((a x).val⁻¹ * s x) = f x
  rw [map_mul,map_inv,show q (a x).val = 1 from (a x).property,inv_one,one_mul,hs]

end Parafree.Pro.Homology.Revised.Stallings

end

/-!
## Stallings' comparison theorem when the target admits central lifts
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Stallings

open Acyclic

variable {F G B V : Type} [Group F] [Group G] [Group B] [Group V] {t : Theory}
  {j : F →* G} {m : ℕ}

/-- Lift the inverse at level n, with an error at the next central level.
The two composites induce the identity one level down. -/
theorem Lifts.step (h : Lifts G) {n : ℕ} (hn : 1 ≤ n)
    (hj : Function.Bijective (onStage j n)) : Function.Bijective (onStage j (n+1)) := by
  let b := MulEquiv.ofBijective (onStage j n) hj
  let q := down F (Nat.le_succ n)
  have hc : q.ker ≤ Subgroup.center (Stage F (n+1)) := by
    unfold q
    rw [stage_down_ker]
    intro x hx
    exact Subgroup.mem_center_iff.mpr fun y => (central_last (nil_stage _ _) hx y).symm.eq
  obtain ⟨f,hf⟩ := h q (stage_down_surjective F _) hc (b.symm.toMonoidHom.comp (quot G n))
  let k := QuotientGroup.lift (lowerCentral G (n+1)) f (lowerCentral_le_ker _ (nil_stage _ _))
  have hk (x : Stage G (n+1)) : down F (Nat.le_succ n) (k x) =
      b.symm (down G (Nat.le_succ n) x) := by
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral G (n+1)) x
    exact DFunLike.congr_fun hf y
  have hl := down_bijective hn (k.comp (onStage j (n+1))) (by
    intro x
    rw [MonoidHom.comp_apply,hk,onStage_down]
    exact b.symm_apply_apply _)
  have hr := down_bijective hn ((onStage j (n+1)).comp k) (by
    intro x
    rw [MonoidHom.comp_apply,onStage_down,hk]
    exact b.apply_symm_apply _)
  refine ⟨fun _ _ he => hl.1 (congrArg k he),?_⟩
  intro y
  obtain ⟨x,hx⟩ := hr.2 y
  exact ⟨k x,hx⟩

def firstIso (G : Type) [Group G] : Stage G 1 ≃* Abelianization G :=
  QuotientGroup.quotientMulEquivOfEq Subgroup.top_lowerCentralSeries_one

theorem at_one (j : F →* G) (hj : Function.Bijective (Abelianization.map j)) :
    Function.Bijective (onStage j 1) := by
  let e := ((firstIso F).trans (MulEquiv.ofBijective (Abelianization.map j) hj)).trans
    (firstIso G).symm
  have he : onStage j 1 = e.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral F 1) x
    rfl
  rw [he]
  exact e.bijective

theorem Lifts.stages (h : Lifts G) (hj : Function.Bijective (Abelianization.map j)) :
    Orr.Stages j := by
  intro i
  induction i with
  | zero =>
    have hz (L : Type) [Group L] (x : Stage L 0) : x = 1 := by
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral L 0) x
      exact quot_eq_one.mpr (Subgroup.mem_top a)
    exact ⟨fun x y _ => (hz _ x).trans (hz _ y).symm,
      fun x => ⟨1,(map_one _).trans (hz _ x).symm⟩⟩
  | succ i ih =>
    cases i with
    | zero => exact at_one j hj
    | succ i => exact h.step (by omega) ih

open CategoryTheory CategoryTheory.Limits

theorem ab_iso (j : F →* G) (hj : IsIso (Orr.inducedH j 1)) :
    Function.Bijective (Abelianization.map j) := by
  have hi := (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (Orr.inducedH j 1))
  have hs := (ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi (Orr.inducedH j 1))
  constructor
  · intro x y he
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (commutator F) x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (commutator F) y
    have hc : Orr.letter a = Orr.letter b := by
      apply hi
      apply (Orr.first G).injective
      rw [Orr.letter_map,Orr.letter_map,Orr.first_letter,Orr.first_letter]
      exact congrArg Additive.ofMul he
    have hu := congrArg (Orr.first F) hc
    rw [Orr.first_letter,Orr.first_letter] at hu
    exact congrArg Additive.toMul hu
  intro x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (commutator G) x
  obtain ⟨b,hb⟩ := hs (Orr.letter a)
  obtain ⟨y,rfl⟩ := Orr.letter_surj F b
  have hu := congrArg (Orr.first G) hb
  rw [Orr.letter_map,Orr.first_letter,Orr.first_letter] at hu
  exact ⟨Abelianization.of y,congrArg Additive.toMul hu⟩

theorem compare [Module.Free ℤ (Ab F)] (j : F →* G)
    (h₁ : IsIso (Orr.inducedH j 1)) (h₂ : IsZero (Surface.second ℤ G)) : Orr.Stages j := by
  have hj := ab_iso j h₁
  let e : Ab F ≃+ Ab G := MulEquiv.toAdditive (MulEquiv.ofBijective (Abelianization.map j) hj)
  let _ := Module.Free.of_equiv e.toIntLinearEquiv
  let _ := ModuleCat.subsingleton_of_isZero h₂
  exact lifts.stages hj

end Parafree.Pro.Homology.Revised.Stallings

end

/-!
## Weight from the abelianization and the normal meridians
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Stallings

open Acyclic

variable {F G B V : Type} [Group F] [Group G] [Group B] [Group V] {t : Theory}
  {j : F →* G} {m : ℕ}

abbrev Bit := Multiplicative (ZMod 2)

theorem normal_ext {I : Type} {s : I → G} (hn : Subgroup.normalClosure (Set.range s) = ⊤)
    {f g : G →* Bit} (h : ∀ i, f (s i) = g (s i)) : f = g := by
  have he : Subgroup.normalClosure (Set.range s) ≤ (f / g).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    change f (s i) / g (s i) = 1
    rw [h,div_self']
  rw [hn] at he
  exact MonoidHom.ext fun x => div_eq_one.mp
    (show f x / g x = 1 from he (Subgroup.mem_top x))

/-- The characters through a free abelianization distinguish all assignments. -/
theorem characters (h : IsParafree G m) :
    ∃ b : (Fin m → Bit) → G →* Bit, Function.Injective b := by
  obtain ⟨e⟩ := h.2 1
  let v := ((firstIso G).symm.trans e).trans (firstIso (FreeGroup (Fin m)))
  let f := v.toMonoidHom.comp (Abelianization.of : G →* Abelianization G)
  have hf : Function.Surjective f :=
    v.surjective.comp (QuotientGroup.mk'_surjective (commutator G))
  let b (u : Fin m → Bit) := (Abelianization.lift (FreeGroup.lift u)).comp f
  refine ⟨b,?_⟩
  intro u w he
  funext i
  obtain ⟨x,hx⟩ := hf (Abelianization.of (FreeGroup.of i))
  have hi := DFunLike.congr_fun he x
  simp only [b,MonoidHom.comp_apply,hx,Abelianization.lift_apply_of,
    FreeGroup.lift_apply_of] at hi
  exact hi

theorem lower_weight (h : IsParafree G m) {r : ℕ} (s : Fin r → G)
    (hn : Subgroup.normalClosure (Set.range s) = ⊤) : m ≤ r := by
  classical
  obtain ⟨b,hb⟩ := characters h
  let v (u : Fin m → Bit) := fun i => b u (s i)
  have hv : Function.Injective v := fun _ _ he => hb (normal_ext hn (congrFun he))
  have hh := Fintype.card_le_of_injective v hv
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hh
  have ht : 1 < Fintype.card Bit := Fintype.one_lt_card
  by_contra! hmr
  exact (not_lt_of_ge hh) (Nat.pow_lt_pow_right ht hmr)

/-- Weight m, with a specific family of m normal generators. -/
def Minimal (s : Fin m → G) : Prop :=
  Subgroup.normalClosure (Set.range s) = ⊤ ∧
  ∀ r : ℕ, ∀ b : Fin r → G, Subgroup.normalClosure (Set.range b) = ⊤ → m ≤ r

theorem minimal_red (h : Genus G m) {s : Fin m → G}
    (hn : Subgroup.normalClosure (Set.range s) = ⊤) :
    Minimal ((reduceGroup G) ∘ s) := by
  refine ⟨?_,fun _ b => lower_weight h.parafree b⟩
  rw [Set.range_comp,← Subgroup.map_normalClosure _ _ (QuotientGroup.mk'_surjective _),
    hn,Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]

end Parafree.Pro.Homology.Revised.Stallings

end

/-!
## The algebraic hypotheses for slicing and the longitude quotient of a disk exterior
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Stallings

open Acyclic

variable {F G B V : Type} [Group F] [Group G] [Group B] [Group V] {t : Theory}
  {j : F →* G} {m : ℕ}

open CategoryTheory CategoryTheory.Limits Orr
open scoped commutatorElement

variable {μ : FreeGroup (Fin m) →* G} {j : G →* B}

theorem meridian_stages (h₁ : IsIso (inducedH μ 1))
    (h₂ : IsZero (Surface.second ℤ G)) : Stages μ := by
  let _ := Central.freeAb (Fin m)
  exact compare _ h₁ h₂

theorem meridian_genus (hs : Stages μ) : Genus G m :=
  fun i => ⟨inverse hs i⟩

/-- All the stated group and homology conditions on the specific quotient
in §9.4. Both conventions for trivial coefficients modulo two are recorded. -/
theorem cochran [Group.FG G] (h₁ : IsIso (inducedH μ 1))
    (h₂ : IsZero (Surface.second ℤ G))
    (hn : Subgroup.normalClosure (Set.range (μ ∘ FreeGroup.of)) = ⊤) :
    Stages μ ∧ Function.Surjective (reduceGroup G) ∧
    (reduceGroup G).ker = residual G ∧ Group.IsFinitelyPresented (red G) ∧
    Minimal ((reduceGroup G) ∘ (μ ∘ FreeGroup.of)) ∧
    IsZero (Surface.second ℤ (red G)) ∧
    IsZero (groupHomology (trivial (red G)) 4) ∧
    IsZero (groupHomology (Rep.trivial ℤ (red G) (ZMod 2)) 3) ∧
    IsZero (groupHomology (Surface.trivial (ZMod 2) (red G)) 3) := by
  have hs := meridian_stages h₁ h₂
  have hg := meridian_genus hs
  obtain ⟨hp,hf,hpd,hz,_⟩ := theoremE_groups hg
  exact ⟨hs,QuotientGroup.mk'_surjective _,QuotientGroup.ker_mk' _,hf,minimal_red hg hn,
    hz 2 le_rfl,hz 4 (by decide),vanishes_of_pd hpd _ _ le_rfl,
    vanishes_of_pd (parafree_pd hp (ZMod 2)) _ _ le_rfl⟩

theorem quotient_injection (hs : Stages j) :
    ∃ e : red G →* red B, Function.Injective e ∧
      e.comp (reduceGroup G) = (reduceGroup B).comp j := by
  let p := (reduceGroup B).comp j
  have hk : p.ker = residual G := by
    ext x
    change (QuotientGroup.mk (j x) : B ⧸ residual B) = 1 ↔ x ∈ residual G
    rw [QuotientGroup.eq_one_iff,residual,residual,Subgroup.mem_iInf,Subgroup.mem_iInf]
    constructor
    · intro hx i
      apply quot_eq_one.mp
      apply (hs i).1
      rw [onStage_quot,quot_eq_one.mpr (hx i),map_one]
    exact fun hx i => lower_map j i (hx i)
  let e := QuotientGroup.lift (residual G) p hk.ge
  refine ⟨e,?_,rfl⟩
  apply (injective_iff_map_eq_one e).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (residual G) x
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [← hk]
  exact hx

/-- For a disk exterior group B and its boundary map j, the two homology
isomorphisms in degree one and vanishing H₂(B) suffice for the conclusion. -/
theorem slice_groups [Group.FG G] [Group.FG B] (hμ : IsIso (inducedH (j.comp μ) 1))
    (hj : IsIso (inducedH j 1)) (h₂ : IsZero (Surface.second ℤ B)) :
    Stages (j.comp μ) ∧ Stages j ∧
    ⁅(⊤ : Subgroup G),residual G⁆ = residual G ∧
    ⁅(⊤ : Subgroup B),residual B⁆ = residual B ∧
    ∃ e : red G →* red B, Function.Injective e ∧
      e.comp (reduceGroup G) = (reduceGroup B).comp j := by
  have hs := meridian_stages hμ h₂
  have hb := meridian_genus hs
  let _ := Central.freeAb (Fin m)
  let b := MulEquiv.ofBijective _ (ab_iso _ hμ)
  let c := MulEquiv.ofBijective _ (ab_iso _ hj)
  let e : Ab (FreeGroup (Fin m)) ≃+ Ab G := MulEquiv.toAdditive (b.trans c.symm)
  let _ := Module.Free.of_equiv e.toIntLinearEquiv
  have ht := compare _ hj h₂
  have hg : Genus G m :=
    fun n => ⟨(MulEquiv.ofBijective _ (ht n)).trans (inverse hs n)⟩
  exact ⟨hs,ht,hg.perfect,hb.perfect,quotient_injection ht⟩

end Parafree.Pro.Homology.Revised.Stallings

end
