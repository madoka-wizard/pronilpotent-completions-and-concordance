module

public import Parafree.OpenLifts
import Lean.Elab.Tactic.Omega

/-!
# Separating a noncommuting pair by two characters in a p-open subgroup
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {p r : ℕ}


def Distinguishes (p : ℕ) (g h : G) : Prop :=
  ∃ χ : G →* Cp p, χ g = 1 ∧ χ h ≠ 1

theorem finite_pair_char [Finite Q] (hp : p.Prime) (hq : IsPGroup p Q)
    {x y : Q} (hn : ¬ Commute x y) (hs : Subgroup.closure ({x,y} : Set Q) = ⊤) :
    Distinguishes p x y := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hc : Subgroup.zpowers x ≠ ⊤ := by
    intro he
    have := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,he⟩
    exact hn (mul_comm' _ _)
  obtain ⟨M,hm,hM,hne⟩ := maximal_normal hp hq hc
  let _ : Nontrivial (Q ⧸ M) := QuotientGroup.nontrivial_iff.mpr hne
  obtain ⟨f,hf⟩ := finite_p_group_character hp (hq.to_quotient M)
  let χ := f.comp (QuotientGroup.mk' M)
  have he : χ x = 1 := by
    rw [show χ x = f (↑x : Q ⧸ M) from rfl,(QuotientGroup.eq_one_iff _).mpr
      (hm (Subgroup.mem_zpowers x)),map_one]
  refine ⟨χ,he,fun hy => ?_⟩
  have hker : Subgroup.closure ({x,y} : Set Q) ≤ χ.ker := by
    apply (Subgroup.closure_le _).mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact he
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact hy
  rw [hs] at hker
  have hon : Function.Surjective χ := hf.comp (QuotientGroup.mk'_surjective M)
  obtain ⟨a,ha⟩ := exists_ne (1 : Cp p)
  obtain ⟨z,rfl⟩ := hon a
  exact ha (hker (Subgroup.mem_top z))

theorem closure_pair {x y : Q} {C : Subgroup Q}
    (hC : Subgroup.closure ({x,y} : Set Q) = C) (hx : x ∈ C) (hy : y ∈ C) :
    Subgroup.closure ({⟨x,hx⟩,⟨y,hy⟩} : Set C) = ⊤ := by
  let A := Subgroup.closure ({⟨x,hx⟩,⟨y,hy⟩} : Set C)
  have he : A.map C.subtype = C := by
    rw [show A = Subgroup.closure _ from rfl,MonoidHom.map_closure,
      Set.image_insert_eq,Set.image_singleton]
    exact hC
  apply top_unique
  intro z _
  have hmem : z.val ∈ A.map C.subtype := he.symm ▸ z.property
  obtain ⟨w,hw,heq⟩ := Subgroup.mem_map.mp hmem
  exact (show w = z from Subtype.ext heq) ▸ hw

theorem open_pair [Group.FG G] [Nontrivial G] (h : IsParafree G r)
    (hp : p.Prime) (hr : ResiduallyP G p) {x y : G} (hn : ¬ Commute x y) :
    ∃ (B : Subgroup G) (hx : x ∈ B) (hy : y ∈ B),
      B.FiniteIndex ∧ Lifts B p ∧ (∃ i, pSeries G p i ≤ B) ∧
      Distinguishes p (⟨x,hx⟩ : B) ⟨y,hy⟩ ∧ Distinguishes p (⟨y,hy⟩ : B) ⟨x,hx⟩ := by
  have hne : x*y*(y*x)⁻¹ ≠ 1 := fun e => hn (mul_inv_eq_one.mp e)
  obtain ⟨Q,hQ,hf,hq,f,he⟩ := hr _ hne
  rw [map_mul,map_inv,map_mul,map_mul,ne_eq,mul_inv_eq_one] at he
  let C := Subgroup.closure ({f x,f y} : Set Q)
  have hx : f x ∈ C := Subgroup.subset_closure (by simp)
  have hy : f y ∈ C := Subgroup.subset_closure (by simp)
  let a : C := ⟨_,hx⟩
  let b : C := ⟨_,hy⟩
  have hnc : ¬ Commute a b := fun e => he (congrArg Subtype.val e)
  have hs : Subgroup.closure ({a,b} : Set C) = ⊤ := closure_pair rfl _ _
  obtain ⟨χ,hχ,hχ'⟩ := finite_pair_char hp (hq.to_subgroup C) hnc hs
  obtain ⟨ψ,hψ,hψ'⟩ := finite_pair_char hp (hq.to_subgroup C)
    (x := b) (y := a) (fun e => hnc e.symm) (by rwa [Set.pair_comm])
  let B := C.comap f
  let q : B →* C := (f.comp B.subtype).codRestrict C (fun g => g.property)
  obtain ⟨i,hi⟩ := pSeries_le_ker hp hq f
  exact ⟨B,hx,hy,Subgroup.finiteIndex_of_le (MonoidHom.ker_le_comap f C),
    open_lifts hp hq h.rank_pos (h.countsPLifts hp) f C,
    ⟨i,hi.trans (MonoidHom.ker_le_comap _ _)⟩,⟨χ.comp q,hχ,hχ'⟩,⟨ψ.comp q,hψ,hψ'⟩⟩

end Parafree.Fractions
