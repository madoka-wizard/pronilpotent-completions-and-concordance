module

public import Parafree.ProCentral
public import Parafree.Wreath
import Lean.Elab.Tactic.Omega

/-!
# Finite tests and the induced p-topology on every subgroup
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z

variable {α G J : Type u} [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

abbrev P (α : Type u) := Completion (FreeGroup α)

/-- A finite p-group image originating at one nilpotent level of the completion. -/
def OpenAt (p : ℕ) (e : G →* P α) (H : Subgroup G) : Prop :=
  ∃ (R : Type u) (_ : Group R) (_ : Finite R), IsPGroup p R ∧
    ∃ f : P α →* R, FiniteLevel f ∧ (f.comp e).ker ≤ H

def Small (p : ℕ) (e : G →* P α) (f : G →* B) : Prop :=
  OpenAt p e f.ker

def ClosedAt (p : ℕ) (e : G →* P α) (H : Subgroup G) : Prop :=
  ∀ x ∉ H, ∃ U : Subgroup G, OpenAt p e U ∧ H ≤ U ∧ x ∉ U

variable {e : G →* P α} {H L : Subgroup G} {f : G →* B} {g : G →* D}

theorem OpenAt.mono (h : OpenAt p e H) (hl : H ≤ L) : OpenAt p e L := by
  obtain ⟨R,hr,hf,hp,q,hq,hu⟩ := h
  exact ⟨R,hr,hf,hp,q,hq,hu.trans hl⟩

theorem OpenAt.finiteIndex (h : OpenAt p e H) : H.FiniteIndex := by
  obtain ⟨R,hr,hf,hp,q,hq,hu⟩ := h
  exact Subgroup.finiteIndex_of_le hu

theorem OpenAt.closed (h : OpenAt p e H) : ClosedAt p e H :=
  fun _ hx => ⟨_,h,le_rfl,hx⟩

theorem OpenAt.comap (h : OpenAt p e H) (t : J →* G) :
    OpenAt p (e.comp t) (H.comap t) := by
  obtain ⟨R,hr,hf,hp,q,hq,hu⟩ := h
  exact ⟨R,hr,hf,hp,q,hq,fun _ hx => hu hx⟩

theorem OpenAt.map_subtype {U : Subgroup H} (h : OpenAt p e H)
    (hu : OpenAt p (e.comp H.subtype) U) : OpenAt p e (U.map H.subtype) := by
  obtain ⟨R,hr,hf,hp,a,ha,hl⟩ := h
  obtain ⟨S,hs,hg,ht,b,hb,hb'⟩ := hu
  have hc : IsPGroup p (R × S) := by
    intro x
    obtain ⟨n,hn⟩ := hp x.1
    obtain ⟨m,hm⟩ := ht x.2
    exact ⟨n+m,Prod.ext (by change x.1 ^ p ^ (n+m) = 1;rw [pow_add,pow_mul,hn,one_pow])
      (by change x.2 ^ p ^ (n+m) = 1;rw [add_comm,pow_add,pow_mul,hm,one_pow])⟩
  refine ⟨_,inferInstance,inferInstance,hc,a.prod b,ha.prod hb,?_⟩
  intro x hx
  have h₁ : x ∈ H := hl (show a (e x) = 1 from congrArg Prod.fst (MonoidHom.mem_ker.mp hx))
  exact Subgroup.mem_map.mpr ⟨⟨x,h₁⟩,hb' (congrArg Prod.snd (MonoidHom.mem_ker.mp hx)),rfl⟩

theorem OpenAt.inf (h : OpenAt p e H) (hl : OpenAt p e L) : OpenAt p e (H ⊓ L) := by
  apply (h.map_subtype (hl.comap H.subtype)).mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x.property,hx⟩

theorem open_top (e : G →* P α) (p : ℕ) : OpenAt p e ⊤ := by
  refine ⟨PUnit.{u+1},inferInstance,inferInstance,fun _ => ⟨0,Subsingleton.elim _ _⟩,
    1,⟨0,fun _ _ => ?_⟩,le_top⟩
  exact Subsingleton.elim _ _

theorem open_iInf {I : Type z} [Finite I] {U : I → Subgroup G}
    (h : ∀ i, OpenAt p e (U i)) : OpenAt p e (⨅ i, U i) := by
  classical
  let _ := Fintype.ofFinite I
  have ht (s : Finset I) : OpenAt p e (⨅ i ∈ s, U i) := by
    induction s using Finset.induction_on with
    | empty => simpa using open_top e p
    | @insert i s hi ih => exact ((h i).inf ih).mono (by
        intro x hx
        rw [Subgroup.mem_iInf]
        intro j
        rw [Subgroup.mem_iInf]
        intro hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hx.1
        exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx.2 j) hj)
  simpa using ht Finset.univ

theorem Small.openAt (h : Small p e f) : OpenAt p e f.ker := h

theorem Small.comp (h : Small p e f) (t : B →* D) : Small p e (t.comp f) :=
  h.openAt.mono (fun x hx => MonoidHom.mem_ker.mpr (by
    rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one]))

theorem Small.pre (h : Small p e f) (t : J →* G) : Small p (e.comp t) (f.comp t) :=
  h.openAt.comap t

theorem Small.prod (h : Small p e f) (k : Small p e g) : Small p e (f.prod g) :=
  by rw [Small,MonoidHom.ker_prod];exact h.openAt.inf k.openAt

theorem Small.of_ker (h : Small p e f) (hk : f.ker ≤ g.ker) : Small p e g :=
  h.openAt.mono hk

theorem OpenAt.sub (h : OpenAt p e H) (L : Subgroup G) :
    OpenAt p (e.comp L.subtype) (H.subgroupOf L) := h.comap _

theorem Small.restrict {H : Subgroup B} (h : Small p e f) (hf : ∀ x, f x ∈ H) :
    Small p e (f.codRestrict H hf) :=
  h.of_ker (fun _ hx => Subtype.ext (MonoidHom.mem_ker.mp hx))

theorem small_test {R : Type u} [Group R] [Finite R] (hq : IsPGroup p R)
    {q : P α →* R} (h : FiniteLevel q) (e : G →* P α) : Small p e (q.comp e) :=
  ⟨R,inferInstance,inferInstance,hq,q,h,le_rfl⟩

theorem small_residual (he : Function.Injective e) (hp : p.Prime) {x : G} (hx : x ≠ 1) :
    ∃ (R : Type u) (_ : Group R) (_ : Finite R), IsPGroup p R ∧
      ∃ q : G →* R, Small p e q ∧ q x ≠ 1 := by
  obtain ⟨B,hB,hf,ht,f,hg,h⟩ := finite_test hp (show e x ≠ 1 from
    fun h => hx (he (h.trans (map_one _).symm)))
  let t : B ≃* ULift.{u} B := MulEquiv.ulift.symm
  exact ⟨_,inferInstance,inferInstance,ht.of_equiv t,_,
    small_test (ht.of_equiv t) (hg.comp t.toMonoidHom) e,
    fun h' => h (t.injective (h'.trans (map_one t).symm))⟩

end Parafree.Pro
