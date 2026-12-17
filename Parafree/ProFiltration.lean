module

public import Parafree.ProCharacters
import Lean.Elab.Tactic.Omega

/-!
# Normality, monotonicity and closedness of the relative filtrations
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z

variable {α G J : Type u} [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

variable {e : G →* P α} {U V : Subgroup G} {m : ℕ}

def testsAt (e : G →* P α) (p m : ℕ) (U : Subgroup G) : Subgroup G :=
  (testKernel (e.comp U.subtype) p m).map U.subtype

def coresAt (e : G →* P α) (p : ℕ) (U : Subgroup G) : Subgroup G :=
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

theorem testsAt_le (e : G →* P α) (p m : ℕ) (U : Subgroup G) :
    testsAt e p m U ≤ U := Subgroup.map_subtype_le _

theorem coresAt_le (e : G →* P α) (p : ℕ) (U : Subgroup G) :
    coresAt e p U ≤ testsAt e p p U := Subgroup.map_mono (full_le_test _ _)

theorem testsAt_mono (e : G →* P α) (p m : ℕ) (h : U ≤ V) :
    testsAt e p m U ≤ testsAt e p m V := by
  intro x hx
  have hx' := testsAt_le _ _ _ _ hx
  rw [mem_testsAt (h hx')]
  intro f hf
  exact (mem_testsAt hx').mp hx _ (hf.pre (Subgroup.inclusion h))

theorem coresAt_mono (e : G →* P α) (p : ℕ) (h : U ≤ V) :
    coresAt e p U ≤ coresAt e p V := by
  intro x hx
  have hx' : x ∈ U := Subgroup.map_subtype_le _ hx
  rw [mem_coresAt (h hx')]
  exact fun n => testsAt_mono e p _ h ((mem_coresAt hx').mp hx n)

instance tests_normal (e : G →* P α) (p m : ℕ) (U : Subgroup G) [hu : U.Normal] :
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

instance cores_normal (e : G →* P α) (p : ℕ) (U : Subgroup G) [hu : U.Normal] :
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

end Parafree.Pro
