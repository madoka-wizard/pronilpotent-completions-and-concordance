module

public import Parafree.LocalHyperbolic
import Lean.Elab.Tactic.Omega

/-!
# Finite presentability through finite extensions
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

open Dehn

theorem finite_extension [Group.FG G] (H : Subgroup G) [H.FiniteIndex]
    (hp : Group.IsFinitelyPresented H) : Group.IsFinitelyPresented G := by
  classical
  obtain ⟨S,hS,π,hπ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp
    (inferInstance : Group.FG G)
  let _ := hS.fintype
  obtain ⟨n,f,hf,R,hR,he⟩ := hp.out
  have surj := hπ
  choose v hv using surj
  let i : FreeGroup (Fin n) →* FreeGroup S :=
    FreeGroup.lift fun j => v (f (FreeGroup.of j)).val
  have hi (a) : π (i a) = (f a).val := by
    have hh : π.comp i = H.subtype.comp f := by
      apply FreeGroup.ext_hom
      intro j
      unfold i
      rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,hv]
      rfl
    exact DFunLike.congr_fun hh a
  let Q := G ⧸ H
  let q : G → Q := QuotientGroup.mk
  let t (a : Q) := v (Extension.repr H a)
  have ht (a) : π (t a) = Extension.repr H a := hv _
  have split (g : G) : ∃ w, g = π (t (q g)) * (f w).val := by
    let r := Extension.repr H (q g)
    have h : r⁻¹*g ∈ H := QuotientGroup.eq.mp (Extension.mk_repr H (q g))
    obtain ⟨w,hw⟩ := hf ⟨_,h⟩
    exact ⟨w,by rw [ht,hw];exact (mul_inv_cancel_left r g).symm⟩
  let J := (S × Bool) × Q
  let step (z : J) := π (letter z.1 * t z.2)
  choose b hb using fun z : J => split (step z)
  let right (z : J) := t (q (step z)) * i (b z)
  let rule (z : J) := letter z.1 * t z.2 * (right z)⁻¹
  let e := Extension.start H
  let A := i '' R ∪ Set.range rule ∪ {t e}
  have valid : A ⊆ π.ker := by
    rintro _ ((⟨a,ha,rfl⟩|⟨z,rfl⟩)|h)
    · apply MonoidHom.mem_ker.mpr
      have hh : a ∈ f.ker := he ▸ Subgroup.subset_normalClosure ha
      rw [hi,MonoidHom.mem_ker.mp hh];rfl
    · apply MonoidHom.mem_ker.mpr
      unfold rule right
      rw [map_mul,map_inv,mul_inv_eq_one,map_mul π (t _),hi]
      exact hb z
    · rw [Set.mem_singleton_iff] at h
      apply MonoidHom.mem_ker.mpr
      rw [h,ht,Extension.repr_start]
  let N := Subgroup.normalClosure A
  let φ := QuotientGroup.mk' N
  have rel (a : FreeGroup S) (ha : a ∈ A) : φ a = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ha)
  have normal (a : FreeGroup S) : ∃ c w, φ a = φ (t c * i w) ∧ π a = π (t c) * (f w).val := by
    obtain ⟨k,hk⟩ := exists_spelling a
    induction hk with
    | nil =>
      refine ⟨e,1,?_,?_⟩
      · rw [map_one,map_one,mul_one,rel (t e) (Or.inr rfl)]
      rw [map_one,ht,Extension.repr_start,map_one,one_mul];rfl
    | @cons l a _ _ ih =>
      obtain ⟨c,w,h₁,h₂⟩ := ih
      let z : J := (l,c)
      have hr := rel (rule z) (Or.inl (Or.inr ⟨z,rfl⟩))
      unfold rule at hr
      rw [map_mul,map_inv,mul_inv_eq_one] at hr
      have hr' : φ (letter l*t c) = φ (t (q (step z))*i (b z)) := hr
      refine ⟨q (step z),b z*w,?_,?_⟩
      · rw [map_mul,h₁,← map_mul,← mul_assoc, map_mul φ (letter l * t c),hr',
          ← map_mul,mul_assoc,map_mul i]
      rw [map_mul,h₂,← mul_assoc,← map_mul]
      change step z * (f w).val = _
      rw [map_mul f,Subgroup.coe_mul,← mul_assoc]
      exact congrArg (· * (f w).val) (hb z)
  apply Group.IsFinitelyPresented.of_surjective π hπ
  refine ⟨A,((hR.image _).union (Set.finite_range _)).union (Set.finite_singleton _),
    le_antisymm (Subgroup.normalClosure_le_normal valid) ?_⟩
  intro a ha
  obtain ⟨c,w,h₁,h₂⟩ := normal a
  rw [MonoidHom.mem_ker.mp ha,ht] at h₂
  have hc : c = e := by
    have hh := congrArg (QuotientGroup.mk : G → G ⧸ H) h₂
    rw [QuotientGroup.mk_mul_of_mem _ (f w).property,Extension.mk_repr] at hh
    exact hh.symm
  rw [hc,Extension.repr_start,one_mul] at h₂
  have hw : w ∈ Subgroup.normalClosure R := he.symm ▸
    (show w ∈ f.ker from MonoidHom.mem_ker.mpr (Subtype.ext h₂.symm))
  have hk : R ⊆ (φ.comp i).ker := fun z hz => MonoidHom.mem_ker.mpr
    (rel (i z) (Or.inl (Or.inl ⟨z,hz,rfl⟩)))
  have hz : φ (i w) = 1 := MonoidHom.mem_ker.mp (Subgroup.normalClosure_le_normal hk hw)
  apply (QuotientGroup.eq_one_iff _).mp
  change φ a = 1
  rw [h₁,hc,map_mul,hz,rel (t e) (Or.inr rfl),mul_one]

theorem of_finite_index {H : Subgroup G} [H.FiniteIndex] (h : Coherent H) :
    Coherent G := by
  intro L hL
  let _ : Group.FG L := (Group.fg_iff_subgroup_fg L).mpr hL
  let e := intersectionSwap H L
  have hf : Group.FG (L.subgroupOf H) :=
    Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  have hp := h _ ((Group.fg_iff_subgroup_fg _).mp hf)
  exact finite_extension _ (Group.IsFinitelyPresented.equiv e.symm)

end Parafree.Coherence
