module

public import Parafree.HmlStepQuotient
public import Parafree.HmlIntegralTransfer
public import Parafree.HmlAssemblyProjective
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## A free module with disjoint lists of generators at different stages
-/

noncomputable section

namespace Parafree.Pro.Resolution

open Fractions Relative Induce Frame Integral Finsupp
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {e : G →* P α} {M : Model G 2}
  {X : Set G}

structure Data (M : Model G 2) (X : Set G) where
  n : G → ℕ
  b : ∀ x : G, Fin (n x) → G
  s : G → Set G
  block : ∀ x, Block M X (Subgroup.closure (Set.range (b x))) (s x)
  contains : ∀ x, x ∈ Subgroup.closure (Set.range (b x))

theorem data (h : Compatible e M) (hX : BasisOn M X) : Nonempty (Data M X) := by
  classical
  have hx (x : G) : ∃ (n : ℕ) (b : Fin n → G) (s : Set G),
      Block M X (Subgroup.closure (Set.range b)) s ∧ x ∈ Subgroup.closure (Set.range b) := by
    obtain ⟨B,s,hB,hx⟩ := hX.block h x
    obtain ⟨Y,hY,hf⟩ := (Subgroup.fg_iff _).mp hB.fg
    let _ := hf.to_subtype
    obtain ⟨n,⟨a⟩⟩ := Finite.exists_equiv_fin Y
    let b (i : Fin n) := (a.symm i).val
    have he : Set.range b = Y := by
      ext y
      exact ⟨by rintro ⟨i,rfl⟩;exact (a.symm i).property,
        fun hy => ⟨a ⟨y,hy⟩,congrArg Subtype.val (a.symm_apply_apply _)⟩⟩
    refine ⟨n,b,s,?_⟩
    rw [he,hY]
    exact ⟨hB,hx⟩
  choose n b s hbs using hx
  exact ⟨⟨n,b,s,fun x => (hbs x).1,fun x => (hbs x).2⟩⟩

namespace Data

variable (D : Data M X)

abbrev I := X ⊕ Σ x : G, Fin (D.n x)

def gen : D.I → G
  | .inl x => x.val
  | .inr ⟨x,i⟩ => D.b x i

def allowed (T : Set G) : Set D.I
  | .inl _ => True
  | .inr ⟨x,_⟩ => x ∈ T

abbrev base (x : X) : D.I := Sum.inl x
abbrev pos (x : G) (i : Fin (D.n x)) : D.I := Sum.inr ⟨x,i⟩
abbrev free := D.I →₀ ℤ[G]
abbrev domain (T : Set G) := Finsupp.supported ℤ[G] ℤ[G] (D.allowed T)
abbrev d := boundary D.gen
def groupAt (T : Set G) := Subgroup.closure (D.gen '' D.allowed T)
def relations (T : Set G) : Submodule ℤ[G] D.free := D.d.ker ⊓ D.domain T

theorem range_at (T : Set G) :
    (D.domain T).map D.d = ideal ℤ (D.groupAt T) := by
  rw [groupAt,Derivative.ideal_closure,Set.image_image]
  exact (Finsupp.span_image_eq_map_linearCombination _ _).symm

end Data

end Parafree.Pro.Resolution

end

/-!
## The image of each group of generators and the absence of initial relations
-/

noncomputable section

namespace Parafree.Pro.Resolution

open Fractions Relative Induce Frame Integral Finsupp
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {e : G →* P α} {M : Model G 2}
  {X : Set G}

namespace Data

variable (D : Data M X)

theorem basis_in (T : Set G) : X ⊆ D.groupAt T := by
  intro x hx
  exact Subgroup.subset_closure ⟨D.base ⟨x,hx⟩,trivial,rfl⟩

theorem block_in {x : G} {T : Set G} (hx : x ∈ T) :
    Subgroup.closure (Set.range (D.b x)) ≤ D.groupAt T := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  exact Subgroup.subset_closure ⟨D.pos x i,hx,rfl⟩

theorem approx (T : Set G) : Locally M X (D.groupAt T) := by
  apply local_of_generators
  rintro _ ⟨y,hy,rfl⟩
  rcases y with y|⟨x,i⟩
  · have hi : {y.val} ⊆ X := Set.singleton_subset_iff.mpr y.property
    exact ⟨_,Piece.basis M (Set.finite_singleton _) hi (hi.trans (D.basis_in _)),
      Subgroup.subset_closure (Set.mem_singleton _)⟩
  exact ⟨_,⟨D.block_in (x := x) hy,(D.block x).fg,
    (D.block x).generates.mono (D.block x).basis⟩,Subgroup.subset_closure (Set.mem_range_self i)⟩

theorem full : D.groupAt Set.univ = ⊤ := by
  apply top_unique
  intro x _
  exact D.block_in (Set.mem_univ x) (D.contains x)

theorem d_range : D.d.range = ideal ℤ (⊤ : Subgroup G) := by
  have he : D.domain Set.univ = ⊤ := by
    apply top_unique
    intro v _
    rw [domain,Finsupp.mem_supported]
    rintro (x|⟨x,i⟩) _
    · trivial
    exact Set.mem_univ x
  rw [← D.full,← D.range_at,he,Submodule.map_top]

theorem d_injective_base (hb : BasisOn M X) : D.relations ∅ = ⊥ := by
  let j : X ↪ D.I := ⟨D.base,Sum.inl_injective⟩
  have hd (x : X →₀ ℤ[G]) : D.d (embDomain j x) = boundary (fun u : X => u.val) x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y h k => rw [embDomain_add,map_add,h,k,map_add]
    | single i r => rw [embDomain_single,d,boundary_single,boundary_single];rfl
  apply bot_unique
  intro v hv
  obtain ⟨hz,hs⟩ := hv
  have hh : (v.support : Set D.I) ⊆ Set.range j := by
    intro u hu
    have := (Finsupp.mem_supported _ v).mp hs hu
    rcases u with x|⟨x,i⟩
    · exact ⟨x,rfl⟩
    exact False.elim this
  let w := comapDomain j v j.injective.injOn
  have he : embDomain j w = v := embDomain_comapDomain hh
  have hw : w = 0 := basis_injective hb
    ((hd w).symm.trans (by rw [he,LinearMap.mem_ker.mp hz,map_zero]))
  rw [Submodule.mem_bot,← he,hw,embDomain_zero]

end Data

end Parafree.Pro.Resolution

end

/-!
## Continuity of the filtration by finite support
-/

noncomputable section

namespace Parafree.Pro.Resolution

open Fractions Relative Induce Frame Integral Finsupp
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {e : G →* P α} {M : Model G 2}
  {X : Set G}

namespace Data

variable (D : Data M X)

theorem allowed_mono {T U : Set G} (h : T ⊆ U) : D.allowed T ⊆ D.allowed U := by
  rintro (x|⟨x,i⟩) hx
  · trivial
  exact h hx

theorem mono : Monotone D.relations :=
  fun _ _ h => inf_le_inf_left _ (Finsupp.supported_mono (D.allowed_mono h))

theorem continuous : Filtration.Continuous D.relations := by
  classical
  intro I _ T ht v hv
  have hh (s : Finset D.I) (hs : (s : Set D.I) ⊆ D.allowed (⋃ i, T i)) :
      ∃ i, (s : Set D.I) ⊆ D.allowed (T i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary I,by simp⟩
    | insert y s hy ih =>
      rw [Finset.coe_insert,Set.insert_subset_iff] at hs
      obtain ⟨i,hi⟩ := ih hs.2
      have : ∃ j, y ∈ D.allowed (T j) := by
        rcases y with x|⟨x,u⟩
        · exact ⟨i,trivial⟩
        change ∃ j, x ∈ T j
        exact Set.mem_iUnion.mp hs.1
      obtain ⟨j,hj⟩ := this
      obtain ⟨k,hik,hjk⟩ := ht i j
      refine ⟨k,?_⟩
      rw [Finset.coe_insert,Set.insert_subset_iff]
      exact ⟨D.allowed_mono hjk hj,hi.trans (D.allowed_mono hik)⟩
  obtain ⟨i,hi⟩ := hh v.support hv.2
  exact ⟨i,hv.1,hi⟩

theorem relations_full : D.relations Set.univ = D.d.ker := by
  apply le_antisymm inf_le_left
  intro x hx
  refine ⟨hx,?_⟩
  change (x.support : Set D.I) ⊆ D.allowed Set.univ
  rintro (u|⟨u,i⟩) _
  · trivial
  exact Set.mem_univ u

end Data

end Parafree.Pro.Resolution

end

/-!
## Coordinates and inclusion of the new free summand
-/

noncomputable section

namespace Parafree.Pro.Resolution

open Fractions Relative Induce Frame Integral Finsupp
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {e : G →* P α} {M : Model G 2}
  {X : Set G}

namespace Data

variable (D : Data M X)

open Translate

def pick (x : G) : D.free →ₗ[ℤ[G]] Row ℤ G (D.n x) where
  toFun v i := v (D.pos x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def put (x : G) : Row ℤ G (D.n x) →ₗ[ℤ[G]] D.free :=
  (std ℤ G _).constr ℕ (fun i => Finsupp.single (D.pos x i) 1)

theorem put_std (x : G) (i : Fin (D.n x)) :
    D.put x (std ℤ G _ i) = Finsupp.single (D.pos x i) 1 :=
  (std ℤ G _).constr_basis _ _ _

theorem pick_put (x : G) (v : Row ℤ G (D.n x)) : D.pick x (D.put x v) = v := by
  classical
  have he : (D.pick x).comp (D.put x) = LinearMap.id := by
    apply (std ℤ G _).ext
    intro i
    rw [LinearMap.comp_apply,put_std,LinearMap.id_apply]
    funext j
    change Finsupp.single (D.pos x i) (1 : ℤ[G]) (D.pos x j) = _
    by_cases hj : j = i
    · subst j; simp [std]
    have hn : D.pos x i ≠ D.pos x j := by simpa [pos] using Ne.symm hj
    rw [Finsupp.single_eq_of_ne (Ne.symm hn)]
    simp [std,hj]
  exact DFunLike.congr_fun he v

theorem d_put (x : G) (v : Row ℤ G (D.n x)) :
    D.d (D.put x v) = weight ℤ (D.b x) v := by
  have he : D.d.comp (D.put x) = weight ℤ (D.b x) := by
    apply (std ℤ G _).ext
    intro i
    rw [LinearMap.comp_apply,put_std,d,boundary_single,one_mul,weight_std]
    rfl
  exact DFunLike.congr_fun he v

theorem put_mem {x : G} {T : Set G} (h : x ∈ T) (v : Row ℤ G (D.n x)) :
    D.put x v ∈ D.domain T := by
  have hh : (D.put x).range ≤ D.domain T := by
    rw [put,Module.Basis.constr_range]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Finsupp.single_mem_supported _ _ (show D.pos x i ∈ D.allowed T from h)
  exact hh ⟨v,rfl⟩

end Data

end Parafree.Pro.Resolution

end

/-!
## Identifying the successive quotient of the modules of relations
-/

noncomputable section

namespace Parafree.Pro.Resolution

open Fractions Relative Induce Frame Integral Finsupp
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {e : G →* P α} {M : Model G 2}
  {X : Set G}

namespace Data

variable (D : Data M X)

open Translate

variable {x : G} {T : Set G}

theorem pick_zero (hx : x ∉ T) {v : D.free} (hv : v ∈ D.domain T) : D.pick x v = 0 := by
  funext i
  exact (Finsupp.mem_supported' _ v).mp hv (D.pos x i) hx

theorem pick_iff (hx : x ∉ T) {v : D.free} (hv : v ∈ D.domain (insert x T)) :
    D.pick x v = 0 ↔ v ∈ D.domain T := by
  refine ⟨fun h => ?_,D.pick_zero hx⟩
  apply (Finsupp.mem_supported' _ v).mpr
  rintro (t|⟨t,i⟩) ht
  · exact False.elim (ht trivial)
  by_cases he : t = x
  · subst t
    exact congrFun h i
  apply (Finsupp.mem_supported' _ v).mp hv
  exact fun H => (Set.mem_insert_iff.mp H).elim he ht

theorem pick_member (hx : x ∉ T) {v : D.free} (hv : v ∈ D.relations (insert x T)) :
    D.pick x v ∈ J ℤ (D.groupAt T) (D.b x) := by
  have hh : D.put x (D.pick x v) - v ∈ D.domain T := by
    refine (D.pick_iff hx ((D.domain (insert x T)).sub_mem
      (D.put_mem (Set.mem_insert _ _) _) hv.2)).mp ?_
    rw [map_sub,pick_put,sub_self]
  rw [mem_J,← D.range_at]
  exact ⟨_,hh,by rw [map_sub,d_put,LinearMap.mem_ker.mp hv.1,sub_zero]⟩

theorem remove (hx : x ∉ T) (r : J ℤ (D.groupAt T) (D.b x)) :
    ∃ v ∈ D.relations (insert x T), D.pick x v = r.val := by
  have hz := mem_J.mp r.property
  rw [← D.range_at] at hz
  obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp hz
  refine ⟨D.put x r.val-w,⟨LinearMap.mem_ker.mpr ?_,?_⟩,?_⟩
  · rw [map_sub,d_put,he,sub_self]
  · exact (D.domain _).sub_mem (D.put_mem (Set.mem_insert _ _) _)
      (Finsupp.supported_mono  (D.allowed_mono (Set.subset_insert x T)) hw)
  rw [map_sub,pick_put,D.pick_zero hx hw,sub_zero]

theorem adds (h : Compatible e M) (hX : BasisOn M X) (T : Set G) (x : G) (hx : x ∉ T) :
    Filtration.Adds (D.relations T) (D.relations (insert x T)) := by
  have hB := D.block x
  have hp := integral_step h hX (D.approx T) hB.finite hB.basis
    (hB.basis.trans (D.basis_in _)) hB.generates
  let f := (D.pick x).comp (D.relations (insert x T)).subtype
  let q := f.codRestrict _ (fun v => D.pick_member hx v.property)
  refine ⟨_,_,_,hp,q,?_,?_⟩
  · intro r
    obtain ⟨v,hv,he⟩ := D.remove hx r
    exact ⟨⟨v,hv⟩,Subtype.ext he⟩
  intro v
  constructor
  · intro hv
    exact ⟨v.property.1,(D.pick_iff hx v.property.2).mp (congrArg Subtype.val hv)⟩
  exact fun hv => Subtype.ext (D.pick_zero hx hv.2)

end Data

end Parafree.Pro.Resolution

end

/-!
## A length-two integral projective resolution of an arbitrary subgroup
-/

noncomputable section

namespace Parafree.Pro.Resolution

open Fractions Relative Induce Frame Integral Finsupp
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {e : G →* P α} {M : Model G 2}
  {X : Set G}

open CategoryTheory Bounds

theorem Data.projective (D : Data M X) (h : Compatible e M) (hX : BasisOn M X) :
    Module.Projective ℤ[G] D.d.ker := by
  rw [← D.relations_full]
  exact Filtration.projective _ D.mono D.continuous (D.d_injective_base hX) (D.adds h hX)

theorem ideal_dimension (he : Function.Injective e) :
    HasProjectiveDimensionLT (asRep ℤ G (ideal ℤ (⊤ : Subgroup G))) 2 := by
  obtain ⟨M,h⟩ := shared_model he Nat.prime_two
  obtain ⟨X,hX⟩ := Frame.basis M
  obtain ⟨D⟩ := data h hX
  rw [← D.d_range]
  apply (Dimension.projective_to_dimension D.d.rangeRestrict D.d.surjective_rangeRestrict
    inferInstance).mp
  rw [LinearMap.ker_rangeRestrict]
  exact D.projective h hX

theorem integral_pd (he : Function.Injective e) :
    HasProjectiveDimensionLT (Rep.trivial ℤ G ℤ) 3 := by
  let _ := projective_rep ℤ G ℤ[G]
  have hs := shortExact ℤ G (exact_trivial ℤ) (ideal ℤ (⊤ : Subgroup G)).injective_subtype
    (toBase_surjective ℤ G)
  have hb : HasProjectiveDimensionLT (asRep ℤ G (Base ℤ G)) 3 :=
    (hs.hasProjectiveDimensionLT_X₃_iff 1
    (show Projective (asRep ℤ G ℤ[G]) from inferInstance)).mpr (ideal_dimension he)
  exact (baseIso ℤ G).symm.retract.hasProjectiveDimensionLT 3

theorem completion_pd (α : Type) :
    HasProjectiveDimensionLT (Rep.trivial ℤ (P α) ℤ) 3 :=
  integral_pd (e := MonoidHom.id _) Function.injective_id

end Parafree.Pro.Resolution

end
