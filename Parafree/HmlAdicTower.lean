module

public import Parafree.HmlAdicTests
public import Parafree.TowerLimit
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Normality, monotonicity and closedness of the relative filtrations (generalizing ProFiltration)
-/

noncomputable section

namespace Parafree.Adic

universe u v w z

variable {F G J : Type u} [Group F] [Tests F] [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

variable {e : G →* F} {U V : Subgroup G} {m : ℕ}

def testsAt (e : G →* F) (p m : ℕ) (U : Subgroup G) : Subgroup G :=
  (testKernel (e.comp U.subtype) p m).map U.subtype

def coresAt (e : G →* F) (p : ℕ) (U : Subgroup G) : Subgroup G :=
  (fullKernel (e.comp U.subtype) p).map U.subtype

theorem mem_mapped {x : G} {L : Subgroup U} (hx : x ∈ U) :
    x ∈ L.map U.subtype ↔ (⟨x,hx⟩ : U) ∈ L := by
  rw [Subgroup.mem_map]
  exact ⟨fun ⟨⟨y,hy⟩,hm,h⟩ => by change y = x at h; subst x; exact hm,fun h => ⟨_,h,rfl⟩⟩

theorem mem_testsAt {x : G} (hx : x ∈ U) :
    x ∈ testsAt e p m U ↔
      ∀ f : U →* Cp m, Small p (e.comp U.subtype) f → f ⟨x,hx⟩ = 1 :=
  (mem_mapped hx).trans mem_testKernel

theorem mem_coresAt {x : G} (hx : x ∈ U) :
    x ∈ coresAt e p U ↔ ∀ n : ℕ, x ∈ testsAt e p (p^n) U := by
  rw [coresAt,mem_mapped hx,mem_fullKernel]
  simp only [mem_testsAt hx]

theorem testsAt_le (e : G →* F) (p m : ℕ) (U : Subgroup G) :
    testsAt e p m U ≤ U := Subgroup.map_subtype_le _

theorem coresAt_le (e : G →* F) (p : ℕ) (U : Subgroup G) :
    coresAt e p U ≤ testsAt e p p U := Subgroup.map_mono (full_le_test _ _)

theorem testsAt_mono (e : G →* F) (p m : ℕ) (h : U ≤ V) :
    testsAt e p m U ≤ testsAt e p m V := by
  intro x hx
  have hx' := testsAt_le _ _ _ _ hx
  rw [mem_testsAt (h hx')]
  intro f hf
  exact (mem_testsAt hx').mp hx _ (hf.pre (Subgroup.inclusion h))

theorem coresAt_mono (e : G →* F) (p : ℕ) (h : U ≤ V) :
    coresAt e p U ≤ coresAt e p V := by
  intro x hx
  have hx' : x ∈ U := Subgroup.map_subtype_le _ hx
  rw [mem_coresAt (h hx')]
  exact fun n => testsAt_mono e p _ h ((mem_coresAt hx').mp hx n)

instance tests_normal (e : G →* F) (p m : ℕ) (U : Subgroup G) [hu : U.Normal] :
    (testsAt e p m U).Normal := by
  constructor
  intro x hx g
  have hx' := testsAt_le _ _ _ _ hx
  let c : U →* U := ((MulAut.conj g).toMonoidHom.comp U.subtype).codRestrict U
    (fun z => hu.conj_mem _ z.property g)
  rw [mem_testsAt (hu.conj_mem x hx' g)]
  intro f hf
  have hfc : Small p (e.comp U.subtype) (f.comp c) := by
    obtain ⟨R,hr,hf,hR,q,hq,hk⟩ := hf
    refine ⟨R,hr,hf,hR,q,hq,fun y hy => hk (show c y ∈ _ from ?_)⟩
    exact (q.comp e).normal_ker.conj_mem _ hy g
  exact (mem_testsAt hx').mp hx _ hfc

instance cores_normal (e : G →* F) (p : ℕ) (U : Subgroup G) [hu : U.Normal] :
    (coresAt e p U).Normal := by
  constructor
  intro x hx g
  have hx' : x ∈ U := Subgroup.map_subtype_le _ hx
  rw [mem_coresAt (hu.conj_mem x hx' g)]
  exact fun n => (tests_normal e p _ U).conj_mem _ ((mem_coresAt hx').mp hx n) _

theorem OpenAt.tests [Group.FG G] (h : OpenAt p e U) [NeZero m] :
    OpenAt p e (testsAt e p m U) := by
  let _ := h.finiteIndex
  exact h.map_subtype (open_testKernel _ _ _)

theorem OpenAt.cores [Group.FG G] (hp : p.Prime) (h : OpenAt p e U) :
    ClosedAt p e (coresAt e p U) := by
  intro x hx
  by_cases hu : x ∈ U
  · rw [mem_coresAt hu] at hx
    obtain ⟨n,hn⟩ := not_forall.mp hx
    let _ := NeZero.mk (pow_ne_zero n hp.ne_zero)
    refine ⟨_,h.tests (m := p^n),fun y hy => ?_,hn⟩
    exact (mem_coresAt (show y ∈ U from Subgroup.map_subtype_le _ hy)).mp hy n
  exact ⟨_,h,Subgroup.map_subtype_le _,hu⟩

end Parafree.Adic

end

/-!
## Cofinality among the finite p-tests of the ambient completion (generalizing ProCofinal)
-/

noncomputable section

namespace Parafree.Adic

universe u v w z

variable {F G J : Type u} [Group F] [Tests F] [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

variable {e : G →* F}

def steps (e : G →* F) (p : ℕ) : ℕ → Subgroup G
  | 0 => ⊤
  | i+1 => testsAt e p p (steps e p i)

def cores (e : G →* F) (p : ℕ) : ℕ → Subgroup G
  | 0 => ⊤
  | i+1 => coresAt e p (steps e p i)

instance steps_normal (e : G →* F) (p i : ℕ) : (steps e p i).Normal := by
  induction i with
  | zero => rw [steps];infer_instance
  | succ i ih => rw [steps];exact tests_normal _ _ _ _

instance cores_normal' (e : G →* F) (p i : ℕ) : (cores e p i).Normal := by
  cases i with
  | zero => rw [cores];infer_instance
  | succ i => rw [cores];infer_instance

theorem steps_desc (e : G →* F) (p : ℕ) : Antitone (steps e p) :=
  antitone_nat_of_succ_le fun _ => testsAt_le _ _ _ _

theorem cores_desc (e : G →* F) (p : ℕ) : Antitone (cores e p) := by
  apply antitone_nat_of_succ_le
  intro i
  cases i with
  | zero => exact le_top
  | succ i => exact coresAt_mono _ _ (testsAt_le _ _ _ _)

theorem cores_le (e : G →* F) (p i : ℕ) : cores e p i ≤ steps e p i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact coresAt_le _ _ _

theorem open_steps [Group.FG G] (e : G →* F) (hp : p.Prime) (i : ℕ) :
    OpenAt p e (steps e p i) := by
  induction i with
  | zero => exact open_top _ _
  | succ i ih =>
    let _ := NeZero.mk hp.ne_zero
    exact ih.tests

theorem closed_cores [Group.FG G] (e : G →* F) (hp : p.Prime) (i : ℕ) :
    ClosedAt p e (cores e p i) := by
  cases i with
  | zero => exact (open_top _ _).closed
  | succ i => exact (open_steps e hp i).cores hp

theorem Small.in_series {f : G →* B} (h : Small p e f) (i : ℕ) :
    steps e p i ≤ (pSeries B p i).comap f := by
  induction i with
  | zero => intro _ _;exact Subgroup.mem_top _
  | succ i ih =>
    let U := steps e p i
    let V := pSeries B p i
    let t : U →* V := (f.comp U.subtype).codRestrict V (fun y => ih y.property)
    have ht : Small p (e.comp U.subtype) t := (h.pre U.subtype).restrict _
    intro x hx
    have hu : x ∈ U := testsAt_le _ _ _ _ hx
    exact mem_pStep.mpr ⟨ih hu,fun φ => (mem_testsAt hu).mp hx _ (ht.comp φ)⟩

theorem OpenAt.cofinal {H : Subgroup G} (hp : p.Prime) (h : OpenAt p e H) :
    ∃ i, steps e p i ≤ H := by
  obtain ⟨R,hr,hf,hR,q,hq,hk⟩ := h
  obtain ⟨i,hi⟩ := pSeries_terminates hp hR
  refine ⟨i,fun x hx => hk ?_⟩
  have he := (small_test hR hq e).in_series i hx
  rw [hi] at he
  exact he

theorem steps_sep [FreeTests p F] (he : Function.Injective e) (hp : p.Prime) (x : G) (hx : x ≠ 1) :
    ∃ i, x ∉ steps e p i := by
  obtain ⟨R,hr,hf,hR,q,hq,hx'⟩ := small_residual he hp hx
  obtain ⟨i,hi⟩ := hq.openAt.cofinal hp
  exact ⟨i,fun h => hx' (hi h)⟩

end Parafree.Adic

end

/-!
## A compatible separating tower on each finitely generated subgroup (generalizing ProTower)
-/

noncomputable section

namespace Parafree.Adic

universe u v w z

variable {F G J : Type u} [Group F] [Tests F] [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

open Fractions

variable {e : G →* F}

theorem tower [FreeTests p F] [Group.FG G] (he : Function.Injective e) (hp : p.Prime) :
    ∃ T : Tower G, T.H = steps e p ∧ T.N = cores e p := by
  classical
  let U := steps e p
  let _ : ∀ i, (U i).FiniteIndex := fun i => (open_steps e hp i).finiteIndex
  choose d b' using fun i => full_free hp (e.comp (U i).subtype)
  let b (i : ℕ) := Classical.choice (b' i)
  let c (i : ℕ) (g : U i) :=
    (b i (QuotientGroup.mk' (fullKernel (e.comp (U i).subtype) p) g)).toAdd
  let w (i : ℕ) (x : G) (n : ℕ) :=
    if h : x ∈ U i then if hn : n < d i then c i ⟨x,h⟩ ⟨n,hn⟩ else 0 else 0
  refine ⟨⟨U,cores e p,fun i => inferInstance,fun i => inferInstance,
    fun i => inferInstance,rfl,steps_desc e p,cores_desc e p,
    cores_le e p,?_,w,?_,?_⟩,rfl,rfl⟩
  · intro x hx
    obtain ⟨i,hi⟩ := steps_sep he hp x hx
    exact ⟨i,fun h => hi (cores_le _ _ _ h)⟩
  · intro i x hx y hy
    have hm : c i ⟨x*y,(U i).mul_mem hx hy⟩ = c i ⟨x,hx⟩ + c i ⟨y,hy⟩ := by
      change c i ((⟨x,hx⟩ : U i) * ⟨y,hy⟩) = _
      unfold c
      rw [map_mul,map_mul]
      rfl
    funext n
    by_cases hn : n < d i
    · simp [w,hx,hy,(U i).mul_mem hx hy,hn,hm]
    simp [w,hx,hy,(U i).mul_mem hx hy,hn]
  · intro i x hx
    have hc : w i x = 0 ↔ c i ⟨x,hx⟩ = 0 := by
      constructor
      · intro hz
        funext n
        simpa [w,hx,show n.val < d i from n.isLt] using congrFun hz n.val
      intro hz
      funext n
      simp [w,hx,hz]
    rw [hc,cores,coresAt,mem_mapped hx]
    change b i (QuotientGroup.mk' (fullKernel (e.comp (U i).subtype) p) ⟨x,hx⟩) = 1 ↔ _
    rw [map_eq_one_iff _ (b i).injective]
    exact QuotientGroup.eq_one_iff _


theorem Tower_data [FreeTests p F] [Group.FG G] (he : Function.Injective e) (hp : p.Prime) :
    ∃ T : Tower G, (∀ i, OpenAt p e (T.H i)) ∧ (∀ i, ClosedAt p e (T.N i)) ∧
      ∀ H, OpenAt p e H → ∃ i, T.H i ≤ H := by
  obtain ⟨T,ht,hn⟩ := tower he hp
  exact ⟨T,by rw [ht]; exact open_steps e hp,by rw [hn]; exact closed_cores e hp,
    by rw [ht];exact fun _ h => h.cofinal hp⟩

end Parafree.Adic

end
