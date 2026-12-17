module

public import Parafree.HmlBarArbitrary
public import Parafree.HmlAdicCentralIso
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## A cyclic quotient modulo every positive integer
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open Pro.Homology
open scoped Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L]
  [AddCommGroup V] {n : ℕ}

def RankOne (G : Type) [CommGroup G] : Prop :=
  ∀ d : ℕ, d ≠ 0 → ∃ t : G, ∀ x : G, ∃ i : ℤ, ∃ a : G, x = t^i * a^(d : ℤ)

theorem adic_rank_one {p : ℕ} (hp : p.Prime) (e : G ≃* Multiplicative (Zp p)) :
    RankOne G := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro d hd
  obtain ⟨k,hk⟩ := kernel_mul (p := p) hd
  let t := e.symm (Multiplicative.ofAdd (diagonal p 1))
  refine ⟨t,fun x => ?_⟩
  let i : ℤ := digit (e x).toAdd k
  have hh : red p k ((e x).toAdd - i • diagonal p 1) = 0 := by
    rw [map_sub,map_zsmul]
    have he : red p k (diagonal p 1) = 1 := Int.cast_one
    rw [he,zsmul_eq_mul,mul_one,Int.cast_natCast, digit_spec,sub_self]
  obtain ⟨z,hz⟩ := (hk _).mp hh
  refine ⟨i,e.symm (Multiplicative.ofAdd z),e.injective (Multiplicative.toAdd.injective ?_)⟩
  rw [map_mul,map_zpow,map_zpow,e.apply_symm_apply,e.apply_symm_apply,
    toAdd_mul,toAdd_zpow,toAdd_zpow,natCast_zsmul _ d]
  change (e x).toAdd = i • diagonal p 1 + d • z
  rw [hz,add_comm,sub_add_cancel]

theorem scaled_zero (h : NoFiniteSubgroups G) {d : ℕ} (hl : ∀ l : L, d • l = 0)
    (x : Hom G L n) : d • x = 0 := by
  refine generate h L n (fun v => d • v = 0) (smul_zero _)
    (fun _ _ h h' => by rw [smul_add,h,h',add_zero]) ?_ x
  intro v l
  rw [← map_nsmul,hl,map_zero]

theorem rank_one_rise (h : NoFiniteSubgroups G) {d : ℕ} (hl : ∀ l : L, d • l = 0)
    (t a : G) (i : ℤ) (x : Hom G L n) :
    rise (t^i * a^(d : ℤ)) L n x = i • rise t L n x := by
  refine generate h L n (fun v => rise (t^i * a^(d : ℤ)) L n v = i • rise t L n v)
    (by rw [map_zero,map_zero,zsmul_zero]) (fun _ _ h h' => by rw [map_add,map_add,h,h',zsmul_add]) ?_ x
  intro v l
  rw [rise_mul,shift_zpow h,shift_zpow h,natCast_zsmul,scaled_zero h hl,add_zero]

theorem trivial_finite (h : NoFiniteSubgroups G) (hr : RankOne G)
    (L : Type) [AddCommGroup L] [Finite L] (n : ℕ) (hn : 2 ≤ n) : IsZero (Hom G L n) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let d := Nat.card L
  have hd : d ≠ 0 := Nat.card_pos.ne'
  let _ := Fintype.ofFinite L
  have hl : ∀ l : L, d • l = 0 := by
    intro l
    rw [show d = Fintype.card L from Nat.card_eq_fintype_card]
    exact card_nsmul_eq_zero
  obtain ⟨t,ht⟩ := hr d hd
  have hz : ∀ x : Hom G L (n+2), x = 0 := by
    refine generate h L (n+2) (fun x => x = 0) rfl
      (fun _ _ h h' => by rw [h,h',add_zero]) ?_
    intro v l
    rw [symbol,AddMonoidHom.comp_apply,symbol,AddMonoidHom.comp_apply]
    obtain ⟨i,a,ha⟩ := ht (v 0)
    obtain ⟨j,b,hb⟩ := ht (Fin.tail v 0)
    rw [ha,hb,rank_one_rise h hl,rank_one_rise h hl,map_zsmul,rise_twice,zsmul_zero,zsmul_zero]
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => (hz x).trans (hz y).symm⟩

end Parafree.Adic.Bar

end

/-!
## Induction using the kernel and image of an intertwining operator
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits groupHomology
open scoped Classical
attribute [local instance 2100] Rep.hV2 Submodule.module

variable {G : Type} [CommGroup G] (M : Rep.{0} ℤ G)

variable (r : M ⟶ M)

abbrev kernelRep : Rep.{0} ℤ G := Rep.of r.hom.ker.toRepresentation
abbrev rangeRep : Rep.{0} ℤ G := Rep.of r.hom.range.toRepresentation

def kerIn : kernelRep M r ⟶ M :=
  Rep.ofHom ⟨r.hom.toLinearMap.ker.subtype,fun _ => rfl⟩

def ontoRange : M ⟶ rangeRep M r :=
  Rep.ofHom ⟨r.hom.toLinearMap.rangeRestrict,fun g =>
    LinearMap.ext (fun m => Subtype.ext (Rep.hom_comm_apply r g m))⟩

def imageSeq : ShortComplex (Rep.{0} ℤ G) :=
  ShortComplex.mk (kerIn M r) (ontoRange M r) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact x.property)

theorem image_exact : (imageSeq M r).ShortExact := by
  refine { exact := (Pro.Dimension.exact_at _).mpr ?_
           mono_f := (Rep.mono_iff_injective _).mpr r.hom.toLinearMap.ker.injective_subtype
           epi_g := (Rep.epi_iff_surjective _).mpr ?_ }
  case refine_2 =>
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  intro x
  constructor
  · intro hx
    exact ⟨⟨x,congrArg Subtype.val hx⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact Subtype.ext y.property

theorem image_zero (n : ℕ) (hk : IsZero (groupHomology (kernelRep M r) n))
    (hr : IsZero (groupHomology (rangeRep M r) n)) : IsZero (groupHomology M n) := by
  have he := mapShortComplex₂_exact (image_exact M r) n
  let f := (groupHomology.functor ℤ G n).map (ontoRange M r)
  have hm : Mono f := he.mono_g (hk.eq_of_src _ _)
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y =>
    (ModuleCat.mono_iff_injective _).mp hm
      ((ModuleCat.subsingleton_of_isZero hr).elim _ _)⟩

end Parafree.Adic.Bar

end

/-!
## A finite module with arbitrary abstract action
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits groupHomology
open scoped Classical
attribute [local instance 2100] Rep.hV2

variable {G : Type} [CommGroup G] (M : Rep.{0} ℤ G)

theorem strict_card {A B : Type} [Finite A] [Finite B] (f : A → B) (hf : Function.Injective f)
    (hn : ¬ Function.Surjective f) : Nat.card A < Nat.card B := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective _ hf hn

def intertwine (N : Rep.{0} ℤ G) (f : M →+ N)
    (h : ∀ (g : G) (x : M), f (M.ρ g x) = N.ρ g (f x)) : M ⟶ N :=
  Rep.ofHom ⟨Pro.Homology.Coeff.overZ f,fun g => LinearMap.ext (h g)⟩

theorem trivial_of_pointwise (h : ∀ (g : G) (m : M), M.ρ g m = m)
    (ht : NoFiniteSubgroups G) (hr : RankOne G) [Finite M] (n : ℕ) (hn : 2 ≤ n) :
    IsZero (groupHomology M n) := by
  let T := Tr G M
  let f : M ⟶ T := intertwine M T (AddMonoidHom.id M) h
  have hm := (Rep.mono_iff_injective f).mpr (fun _ _ he => he)
  have he := (Rep.epi_iff_surjective f).mpr (fun m => ⟨m,rfl⟩)
  have hi : IsIso f := isIso_of_mono_of_epi f
  exact (trivial_finite ht hr M n hn).of_iso ((groupHomology.functor ℤ G n).mapIso (asIso f))

theorem all_finite (ht : NoFiniteSubgroups G) (hr : RankOne G)
    [Finite M] (n : ℕ) (hn : 2 ≤ n) : IsZero (groupHomology M n) := by
  induction hd : Nat.card M using Nat.strong_induction_on generalizing M with
  | h d ih =>
    by_cases h : ∀ (g : G) (m : M), M.ρ g m = m
    · exact trivial_of_pointwise M h ht hr n hn
    push Not at h
    obtain ⟨g,m,hm⟩ := h
    let r := subtract M g⁻¹
    have hu : r.hom m ≠ 0 := by
      rw [show r.hom m = M.ρ g m - m from by unfold r;rw [subtract_eval,inv_inv]]
      exact sub_ne_zero.mpr hm
    by_cases hi : Function.Injective r.hom
    · exact central_vanish M g⁻¹ r (subtract_eval _ _) (mul_comm _) ⟨hi,Finite.surjective_of_injective hi⟩ n
    have hs : ¬ Function.Surjective r.hom := mt Finite.injective_iff_surjective.mpr hi
    let _ : Finite (kernelRep M r) := Finite.of_injective _ r.hom.toLinearMap.ker.injective_subtype
    let _ : Finite (rangeRep M r) := Finite.of_injective _ r.hom.toLinearMap.range.injective_subtype
    apply image_zero M r n
    · apply ih (Nat.card (kernelRep M r)) _ _ rfl
      rw [← hd]
      apply strict_card _ r.hom.toLinearMap.ker.injective_subtype
      intro h
      obtain ⟨x,hx⟩ := h m
      exact hu (hx ▸ x.property)
    · apply ih (Nat.card (rangeRep M r)) _ _ rfl
      rw [← hd]
      apply strict_card _ r.hom.toLinearMap.range.injective_subtype
      intro h
      apply hs
      intro v
      obtain ⟨x,hx⟩ := h v
      exact hx ▸ x.property

end Parafree.Adic.Bar

end
