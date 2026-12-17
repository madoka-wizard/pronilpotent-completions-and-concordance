module

public import Parafree.ProTower
public import Parafree.FiniteDetection
import Lean.Elab.Tactic.Omega

/-!
# Separation by continuous tests in quotients and their group algebras
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z

variable {α G J : Type u} [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

open Fractions

def TestResidual (p : ℕ) (e : G →* P α) (q : G →* J) : Prop :=
  ∀ x : J, x ≠ 1 → ∃ (R : Type u) (_ : Group R) (_ : Finite R), IsPGroup p R ∧
    ∃ f : J →* R, Small p e (f.comp q) ∧ f x ≠ 1

variable {e : G →* P α} {q : G →* J}

theorem ClosedAt.testResidual (h : ClosedAt p e q.ker) (hq : Function.Surjective q) :
    TestResidual p e q := by
  intro x hx
  obtain ⟨g,rfl⟩ := hq x
  obtain ⟨H,ho,hk,hn⟩ := h g hx
  obtain ⟨U,hu,hN,hu'⟩ := ho.normal_refine
  let L := q.ker ⊔ U
  have hl : OpenAt p e L := hu.mono le_sup_right
  let _ := hl.finiteIndex
  have hm : q.ker ≤ (QuotientGroup.mk' L).ker := by
    rw [QuotientGroup.ker_mk']
    exact le_sup_left
  obtain ⟨f,_,he⟩ := through q (QuotientGroup.mk' L) (MonoidHom.id J) hm hq
  refine ⟨_,inferInstance,inferInstance,hl.quotient,f,?_,?_⟩
  · apply hl.mono
    intro y hy
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,he (q y) y rfl]
    exact (QuotientGroup.eq_one_iff _).mpr hy
  rw [he (q g) g rfl]
  exact fun h => hn (sup_le hk hu' ((QuotientGroup.eq_one_iff _).mp h))

theorem TestResidual.sub (h : TestResidual p e q) (H : Subgroup G) (U : Subgroup J)
    (t : H →* U) (ht : ∀ x, (t x).val = q x.val) : TestResidual p (e.comp H.subtype) t := by
  intro x hx
  obtain ⟨R,hr,hf,hR,f,hs,hn⟩ := h x.val (fun he => hx (Subtype.ext he))
  refine ⟨R,hr,hf,hR,f.comp U.subtype,?_,hn⟩
  exact (hs.pre H.subtype).of_ker fun y hy => MonoidHom.mem_ker.mpr
    (by change f (t y).val = 1;rw [ht];exact hy)

theorem detect_set (hr : TestResidual p e q) (S : Finset J) :
    ∃ (R : Type u) (_ : Group R) (_ : Finite R), IsPGroup p R ∧
      ∃ f : J →* R, Small p e (f.comp q) ∧ Set.InjOn f (S : Set J) := by
  classical
  let I := {t : ↥S × ↥S // t.1.val ≠ t.2.val}
  have ex (i : I) := hr (i.val.1.val * i.val.2.val⁻¹) (mt mul_inv_eq_one.mp i.property)
  choose R rg rf hp f hs hf using ex
  have ht : IsPGroup p (∀ i, R i) := by
    intro x
    choose n hn using fun i => hp i (x i)
    refine ⟨Finset.univ.sup n,?_⟩
    funext i
    change x i ^ p ^ Finset.univ.sup n = 1
    have hu : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ _)
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hu
    rw [hm,pow_add,pow_mul,hn,one_pow]
  refine ⟨_,inferInstance,inferInstance,ht,MonoidHom.pi f,?_,?_⟩
  · apply (open_iInf (fun i => (hs i).openAt)).mono
    intro x hx
    exact funext fun i => Subgroup.mem_iInf.mp hx i
  intro x hx y hy he
  by_contra hn
  let i : I := ⟨(⟨x,hx⟩,⟨y,hy⟩),hn⟩
  have hh : f i x = f i y := congrFun he i
  exact hf i (by change f i (x*y⁻¹) = 1;rw [map_mul,map_inv,hh,mul_inv_cancel])

theorem detect_ring (hr : TestResidual p e q) {a : GroupRing J p} (ha : a ≠ 0) :
    ∃ (R : Type u) (_ : Group R) (_ : Finite R), IsPGroup p R ∧
      ∃ f : J →* R, Small p e (f.comp q) ∧ push p f a ≠ 0 := by
  obtain ⟨R,hg,hf,hp,k,hk,hq⟩ := detect_set hr a.coeff.support
  refine ⟨R,hg,hf,hp,k,hk,fun h => ha ?_⟩
  exact push_injOn hq (Finset.Subset.refl _) (by simp) (h.trans (map_zero _).symm)

end Parafree.Pro
