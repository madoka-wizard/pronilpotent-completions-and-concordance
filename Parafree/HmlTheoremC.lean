module

public import Parafree.HmlBarFinite
public import Parafree.HmlUpper
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Theorem C(i) for arbitrary rank and every finite abstract module
-/

noncomputable section

namespace Parafree.Adic

open CategoryTheory CategoryTheory.Limits Delta Bar
open scoped Classical

variable {α : Type} {p : ℕ}

@[instance_reducible] def abelianStructure {G : Type} [Group G] {C : Subgroup G} (h : MaximalAbelian C) :
    CommGroup C :=
  { (inferInstance : Group C) with
    mul_comm := fun a b => Subtype.ext (h.1 _ a.property _ b.property) }

theorem centralizer_vanish (hp : p.Prime) {C : Subgroup (Limit.Free α p)}
    (hc : MaximalAbelian C) (hn : C ≠ ⊥) (M : Rep.{0} ℤ C) [Finite M] (n : ℕ) (h : 2 ≤ n) :
    IsZero (groupHomology M n) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := abelianStructure hc
  obtain ⟨e⟩ := Limit.maximal_iso hc hn
  have ht := (rigid C.subtype_injective hp).tf
  exact all_finite M ht (adic_rank_one (G := C) hp e) n h

theorem theoremCi (hp : p.Prime) (M : Rep.{0} ℤ (Limit.Free α p)) [Finite M]
    (n : ℕ) (hn : 3 ≤ n) : IsZero (groupHomology M n) := by
  let F := Limit.Free α p
  let s := Delta.reps F
  have hs := (Delta.arbitrary (e := MonoidHom.id F) hp Function.injective_id s M n
    (by omega)).2 hn
  have hz (v : Direct (family (groups s) M n)) : v = 0 := by
    apply DFinsupp.ext
    intro i
    let C := (s.point i).val
    let _ : Finite (Rep.res C.group.subtype M) := inferInstanceAs (Finite M)
    exact (ModuleCat.subsingleton_of_isZero
      (centralizer_vanish hp C.maximal C.nonzero (Rep.res C.group.subtype M) n (by omega))).elim _ _
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := hs x
  obtain ⟨b,rfl⟩ := hs y
  rw [hz a,hz b]

theorem theoremC (α : Type) (hp : p.Prime) :
    (∀ M : Rep.{0} ℤ (Limit.Free α p), Finite M →
      ∀ n : ℕ, 3 ≤ n → IsZero (groupHomology M n)) ∧
    ∀ (U : Subgroup (Limit.Free α p)) (M : Rep.{0} ℤ U),
      Function.Injective (inclusions (groups (Delta.reps U)) M 2) ∧
      ∀ n : ℕ, 3 ≤ n → Function.Bijective (inclusions (groups (Delta.reps U)) M n) :=
  ⟨fun M _ => theoremCi hp M,fun U M => theoremCii hp U (Delta.reps U) M⟩

end Parafree.Adic

end

/-!
## The integral homology of a free pro-p group in degrees at least two
-/

noncomputable section

namespace Parafree.Adic

open CategoryTheory CategoryTheory.Limits Delta Bar
open scoped Classical

variable {α : Type} {p : ℕ}

open Pro.Homology groupHomology

/- The coefficient argument of Lemma 2.4 works for all positive integers. -/
set_option backward.isDefEq.respectTransparency false in
theorem integral (hp : p.Prime) (α : Type) (n : ℕ) (hn : 2 ≤ n) (d : ℕ) (hd : d ≠ 0) :
    Function.Injective (fun x : Hom (Limit.Free α p) ℤ n => d • x) ∧
    (3 ≤ n → Function.Surjective (fun x : Hom (Limit.Free α p) ℤ n => d • x)) := by
  let G := Limit.Free α p
  let _ : NeZero d := ⟨hd⟩
  let A := Bar.Tr G ℤ
  let B := Rep.trivial ℤ G (ZMod d)
  let f : A ⟶ A := d • 𝟙 A
  let g : A ⟶ B := (Rep.trivialFunctor ℤ G).map
    (ModuleCat.ofHom (Coeff.overZ (Int.castAddHom (ZMod d))))
  have he (z : ℤ) : g.hom z = 0 ↔ ∃ x : ℤ, f.hom x = z := by
    change (z : ZMod d) = 0 ↔ ∃ x : ℤ, d • x = z
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd,nsmul_eq_mul,dvd_def,eq_comm]
  have hfg : f ≫ g = 0 := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    exact fun z => (he _).mpr ⟨z,rfl⟩
  let S := ShortComplex.mk f g hfg
  have hs : S.ShortExact := by
    refine @ShortComplex.ShortExact.mk _ _ _ S ?_ ?_ ?_
    · exact (Pro.Dimension.exact_at S).mpr he
    · change Mono f
      rw [Rep.mono_iff_injective]
      exact nsmul_right_injective (M := ℤ) hd
    · change Epi g
      rw [Rep.epi_iff_surjective]
      exact ZMod.intCast_surjective
  let _ := homology_additive ℤ G n
  let _ : Finite B := inferInstanceAs (Finite (ZMod d))
  constructor
  · have hm : Mono ((groupHomology.functor ℤ G n).map (d • 𝟙 A)) :=
      (mapShortComplex₁_exact hs (show n+1 = n+1 from rfl)).mono_g
        ((theoremCi hp B (n+1) (by omega)).eq_of_src _ _)
    rw [Functor.map_nsmul,CategoryTheory.Functor.map_id,ModuleCat.mono_iff_injective] at hm
    exact hm
  · intro hn'
    have hm : Epi ((groupHomology.functor ℤ G n).map (d • 𝟙 A)) :=
      (mapShortComplex₂_exact hs n).epi_f ((theoremCi hp B n hn').eq_of_tgt _ _)
    rw [Functor.map_nsmul,CategoryTheory.Functor.map_id,ModuleCat.epi_iff_surjective] at hm
    exact hm

theorem h2_tf (hp : p.Prime) (α : Type) :
    IsAddTorsionFree (Hom (Limit.Free α p) ℤ 2) :=
  ⟨fun d hd => (integral hp α 2 le_rfl d hd).1⟩

theorem uniquely_divisible (hp : p.Prime) (α : Type) (n : ℕ) (hn : 3 ≤ n)
    (d : ℕ) (hd : d ≠ 0) :
    Function.Bijective (fun x : Hom (Limit.Free α p) ℤ n => d • x) :=
  ⟨(integral hp α n (by omega) d hd).1,(integral hp α n (by omega) d hd).2 hn⟩

end Parafree.Adic

end
