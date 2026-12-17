module

public import Parafree.HmlDeltaShapiro
public import Parafree.HmlDeltaPermutation
public import Parafree.HmlDeltaPart
public import Parafree.HmlDeltaDescent
public import Parafree.HmlDeltaTensor
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Removing orbits with zero homology
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open groupHomology Pro.Dimension
open scoped MonoidAlgebra TensorProduct

attribute [local instance 2100] Rep.hV2

variable {G X I : Type} [Group G] [MulAction G X]
open scoped Classical

variable {H : I → Subgroup G}


variable {J : Type} (T : J → Subgroup G) (M : Rep.{0} ℤ G) (n : ℕ)

def extra (H : I → Subgroup G) (T : J → Subgroup G) (M : Rep.{0} ℤ G) (n : ℕ) :
    Direct (family H M n) →+ Direct (family (Sum.elim H T) M n) :=
  DFinsupp.liftAddHom fun i => DFinsupp.singleAddHom
    (fun z => family (Sum.elim H T) M n z) (.inl i)

theorem extra_one (i : I) (y : family H M n i) :
    extra H T M n (DFinsupp.single i y) = DFinsupp.single (.inl i) y :=
  DFinsupp.liftAddHom_apply_single _ _ _

theorem extra_apply (v : Direct (family H M n)) (i : I) :
    extra H T M n v (.inl i) = v i := by
  induction v using DFinsupp.induction with
  | h0 => rw [map_zero];rfl
  | ha j y v _ _ ih =>
    rw [map_add,extra_one,DFinsupp.add_apply,ih,DFinsupp.add_apply]
    by_cases h : j = i
    · subst j;erw [DFinsupp.single_eq_same,DFinsupp.single_eq_same];rfl
    · erw [DFinsupp.single_eq_of_ne (show (Sum.inl i : I ⊕ J) ≠ .inl j from
        fun he => h (Sum.inl.inj he.symm)),DFinsupp.single_eq_of_ne (Ne.symm h)];rfl

theorem extra_bijective (H : I → Subgroup G) (h : ∀ j, IsZero (family T M n j)) :
    Function.Bijective (extra H T M n) := by
  refine ⟨fun x y he => DFinsupp.ext (fun i => (extra_apply T M n x i).symm.trans
    ((congrArg (fun z : Direct (family (Sum.elim H T) M n) => z (.inl i)) he).trans
      (extra_apply T M n y i))),?_⟩
  intro v
  induction v using DFinsupp.induction with
  | h0 => exact ⟨0,map_zero _⟩
  | ha i x v _ hx ih =>
    obtain ⟨w,hw⟩ := ih
    cases i with
    | inl i => exact ⟨DFinsupp.single i x + w,by erw [map_add,extra_one,hw]⟩
    | inr j => exact False.elim (hx ((ModuleCat.subsingleton_of_isZero (h j)).elim _ _))

theorem extra_comp (H : I → Subgroup G) :
    (inclusions (Sum.elim H T) M n).comp (extra H T M n) = inclusions H M n := by
  apply DFinsupp.addHom_ext
  intro i x
  rw [AddMonoidHom.comp_apply,extra_one,inclusions,inclusions,combine_one]
  have hs := congrArg (fun d : DecidableEq (I ⊕ J) => @DFinsupp.single (I ⊕ J)
    (fun z => family (Sum.elim H T) M n z) _ d (.inl i) x)
    (Subsingleton.elim (inferInstance : DecidableEq (I ⊕ J))
      (fun a b => Classical.propDecidable (a=b)))
  exact (congrArg (inclusions (Sum.elim H T) M n) hs).trans (combine_one
    (A := family (Sum.elim H T) M n) (fun z => induced (Sum.elim H T z) M n) (.inl i) x)

end Parafree.Adic.Delta

end

/-!
## Trivial and cyclic stabilizers make no contribution above degree one
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open groupHomology Pro.Dimension
open scoped MonoidAlgebra TensorProduct

attribute [local instance 2100] Rep.hV2

variable {G X I : Type} [Group G] [MulAction G X]
open scoped Classical

variable {H : I → Subgroup G}


variable {J : Type} (T : J → Subgroup G) (M : Rep.{0} ℤ G) (n : ℕ)

theorem cyclic_zero (h : NoFiniteSubgroups G) (U : Subgroup G) (hc : IsCyclic U) (hn : 2 ≤ n) :
    IsZero (groupHomology (Rep.res U.subtype M) n) := by
  let _ := h.free_cyclic U hc
  exact (Pro.Homology.Revised.tor_of_one (Pro.Homology.Revised.free_pd_one ℤ U)
    (Rep.res U.subtype M) n hn).of_iso (groupHomologyIsoTor _ _)

theorem discard (h : NoFiniteSubgroups G) (hc : ∀ j, IsCyclic (T j)) (hn : 2 ≤ n)
    (hu : Function.Injective (inclusions (Sum.elim H T) M n) ∧
      (3 ≤ n → Function.Surjective (inclusions (Sum.elim H T) M n))) :
    Function.Injective (inclusions H M n) ∧ (3 ≤ n → Function.Surjective (inclusions H M n)) := by
  have he := extra_bijective T M n H (fun j => cyclic_zero M n h _ (hc j) hn)
  rw [← extra_comp T M n H]
  exact ⟨hu.1.comp he.1,fun h' => (hu.2 h').comp he.2⟩

end Parafree.Adic.Delta

end

/-!
## Extending a transversal by the remaining orbits
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open groupHomology Pro.Dimension
open scoped MonoidAlgebra TensorProduct

attribute [local instance 2100] Rep.hV2

variable {G X I : Type} [Group G] [MulAction G X]
open scoped Classical

variable {H : I → Subgroup G}


open MulAction

theorem Reps.sep (s : Reps G X I) {g : G} {i j : I} (h : g • s.point i = s.point j) :
    i = j := by
  have hh := s.at_point 1 j
  rw [one_smul] at hh
  exact (s.at_point g i).symm.trans ((congrArg s.code h).trans hh)

theorem system_exists (q : I → X) (h : ∀ x : X, ∃ i, ∃ g : G, g • q i = x)
    (hu : ∀ (g : G) i j, g • q i = q j → i = j) (hs : ∀ i, H i = stabilizer G (q i)) :
    Nonempty (SystemOfReps G X I H) := by
  choose c g hg using h
  exact ⟨⟨⟨q,c,g,hg,fun a i => hu ((a⁻¹)*g (a • q i)) _ _
    (by rw [mul_smul,hg,inv_smul_smul])⟩,hs⟩⟩

structure Orbits (G X Y : Type) [Group G] [MulAction G X] [MulAction G Y] where
  embed : Y → X
  inj : Function.Injective embed
  commute : ∀ (g : G) y, embed (g • y) = g • embed y
  others : ∀ x ∉ Set.range embed, IsCyclic (stabilizer G x)

namespace Orbits

variable {Y : Type} [MulAction G Y] (e : Orbits G X Y)

def outside : Part G X where
  mem x := x ∉ Set.range e.embed
  stable g x hx := by
    rintro ⟨y,hy⟩
    exact hx ⟨g⁻¹ • y,by rw [e.commute,hy,inv_smul_smul]⟩

theorem group_eq (y : Y) : stabilizer G y = stabilizer G (e.embed y) := by
  ext g
  rw [mem_stabilizer_iff,mem_stabilizer_iff,← e.commute,e.inj.eq_iff]

theorem total (s : Reps G Y I) (hs : ∀ i, H i = s.U i) {J : Type}
    (r : Reps G e.outside.Basis J) :
    Nonempty (SystemOfReps G X (I ⊕ J) (Sum.elim H r.U)) := by
  let q := Sum.elim (fun i => e.embed (s.point i)) (fun j => (r.point j).val)
  apply system_exists q
  · intro x
    by_cases h : x ∈ Set.range e.embed
    · obtain ⟨y,rfl⟩ := h
      exact ⟨.inl (s.code y),s.move y,(e.commute _ _).symm.trans (congrArg e.embed (s.hit y))⟩
    let z : e.outside.Basis := ⟨x,h⟩
    exact ⟨.inr (r.code z),r.move z,congrArg Subtype.val (r.hit z)⟩
  · intro g i j h
    cases i <;> cases j
    · exact congrArg Sum.inl (s.sep (e.inj ((e.commute _ _).trans h)))
    · rename_i i j
      exact False.elim ((r.point j).property ⟨g • s.point i,(e.commute _ _).trans h⟩)
    · rename_i i j
      exact False.elim ((r.point i).property ⟨g⁻¹ • s.point j,by
        rw [e.commute,← show g • (r.point i).val = e.embed (s.point j) from h,inv_smul_smul]⟩)
    · exact congrArg Sum.inr (r.sep (g := g) (Subtype.ext h))
  · rintro (i|j)
    · exact (hs i).trans (e.group_eq _)
    · exact e.outside.stab (r.point j)

theorem cyclic (x : e.outside.Basis) : IsCyclic (stabilizer G x) := by
  rw [e.outside.stab]
  exact e.others _ x.property

end Orbits

end Parafree.Adic.Delta

end

/-!
## The noncyclic part of the orbit space is exactly the conjugacy classes in A(G)
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits MulAction Fractions

variable {G F X : Type} [Group G] [Group F] [MulAction G X] {e : G →* F} {p : ℕ}

theorem large_stab (h : Rigid G) (A : Large G) : stabilizer G A = A.val.group := by
  rw [← Point.stabilizer_eq h]
  apply SetLike.ext
  intro g
  rw [mem_stabilizer_iff,mem_stabilizer_iff]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem marked_orbits (B : Part G X) (C : Marked G B.Basis)
    (h : ∀ x : B.rest.Basis, IsCyclic (stabilizer G x)) :
    Nonempty (Orbits G X (Large G)) := by
  let m := fun a => (C.mark a).val
  refine ⟨⟨m,fun _ _ he => C.inj (Subtype.ext he),
    fun g a => congrArg Subtype.val (C.move g a),?_⟩⟩
  intro x hx
  by_cases hh : B.mem x
  · let z : B.Basis := ⟨x,hh⟩
    have hz : z ∉ Set.range C.mark :=
      fun ⟨a,ha⟩ => hx ⟨a,congrArg Subtype.val ha⟩
    have ht : stabilizer G x = ⊥ :=
      eq_bot_iff.mpr fun g hg => C.free z hz g (Subtype.ext (mem_stabilizer_iff.mp hg))
    rw [ht]
    infer_instance
  let z : B.rest.Basis := ⟨x,hh⟩
  exact (B.rest.stab z) ▸ h z

theorem full_orbits [Tests F] [FreeTests p F] (hp : p.Prime) (he : Function.Injective e) :
    Nonempty (Orbits G (Ambient e) (Large G)) := by
  have h := rigid (e := MonoidHom.id F) Function.injective_id hp
  obtain ⟨b⟩ := live_marked e h (rigid he hp) he
  exact marked_orbits (live e) b (rest_cyclic e h)

end Parafree.Adic.Delta

end

/-!
## Theorem C(ii) for a free pro-p group of arbitrary rank
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits MulAction Fractions

variable {G F X : Type} [Group G] [Group F] [MulAction G X] {e : G →* F} {p : ℕ}

variable {I : Type}

/-- An arbitrary transversal of the conjugacy classes of noncyclic maximal abelian subgroups. -/
abbrev groups (s : Reps G (Large G) I) (i : I) := (s.point i).val.group

theorem arbitrary [Tests F] [FreeTests p F] (hp : p.Prime) (he : Function.Injective e)
    (s : Reps G (Large G) I) (M : Rep.{0} ℤ G) (n : ℕ) (hn : 2 ≤ n) :
    Function.Injective (inclusions (groups s) M n) ∧
      (3 ≤ n → Function.Surjective (inclusions (groups s) M n)) := by
  obtain ⟨b⟩ := full_orbits hp he
  obtain ⟨r⟩ := Reps.exists_reps G b.outside.Basis
  have hh := rigid he hp
  have hs : ∀ i, groups s i = s.U i := fun i => (large_stab hh _).symm
  obtain ⟨t⟩ := b.total s hs r
  exact discard r.U M n hh.tf (fun j => b.cyclic (r.point j)) hn
    (t.transfer M n (reduction hp he M n hn))

abbrev Classes (G : Type) [Group G] := orbitRel.Quotient G (Large G)

def transversal (q : Classes G → Large G)
    (hq : ∀ i, Quotient.mk (orbitRel G (Large G)) (q i) = i) :
    Reps G (Large G) (Classes G) := by
  let c (x : Large G) := Quotient.mk (orbitRel G (Large G)) x
  have hh (x : Large G) : ∃ g : G, g • q (c x) = x := Quotient.exact (hq (c x)).symm
  exact ⟨q,c,fun x => Classical.choose (hh x),fun x => Classical.choose_spec (hh x),
    fun g i => (Quotient.sound (show (orbitRel G (Large G)) (g • q i) (q i) from
      ⟨g,rfl⟩)).trans (hq i)⟩

def reps (G : Type) [Group G] : Reps G (Large G) (Classes G) :=
  transversal Quotient.out Quotient.out_eq

/-- Theorem C(ii), for every choice of representatives, all abstract subgroups and all
coefficients. The source of `inclusions` is the dependent direct sum with finite support. -/
theorem theoremCii {α : Type} {p : ℕ} (hp : p.Prime) (U : Subgroup (Limit.Free α p))
    (s : Reps U (Large U) I) (M : Rep.{0} ℤ U) :
    Function.Injective (inclusions (groups s) M 2) ∧
      ∀ n : ℕ, 3 ≤ n → Function.Bijective (inclusions (groups s) M n) := by
  refine ⟨(arbitrary hp U.subtype_injective s M 2 le_rfl).1,fun n hn => ?_⟩
  have h := arbitrary hp U.subtype_injective s M n (by omega)
  exact ⟨h.1,h.2 hn⟩

end Parafree.Adic.Delta

end
