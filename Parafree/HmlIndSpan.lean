module

public import Parafree.HmlPropositionThree
public import Parafree.HmlDerivativeBasis
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Relations of a finite list of differences modulo a relative ideal
-/

noncomputable section

namespace Parafree.Pro.Induce

open Fractions Relative Translate
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {k : Type} [CommRing k] {n : ℕ} {b : Fin n → G}

def std (k : Type) [CommRing k] (G : Type) [Group G] (n : ℕ) :
    Module.Basis (Fin n) k[G] (Row k G n) := Pi.basisFun k[G] (Fin n)

theorem std_eq (k : Type) [CommRing k] (G : Type) [Group G] (i : Fin n) :
    std k G n i = basisVec k i 1 := by simp [std,basisVec]; rfl

def weight (k : Type) [CommRing k] (b : Fin n → G) : Row k G n →ₗ[k[G]] k[G] :=
  (std k G n).constr ℕ (fun i => difference k (b i))

theorem weight_std (k : Type) [CommRing k] (b : Fin n → G) (i : Fin n) :
    weight k b (std k G n i) = difference k (b i) :=
  (std k G n).constr_basis _ _ _

theorem weight_range (k : Type) [CommRing k] (b : Fin n → G) :
    (weight k b).range = ideal k (Subgroup.closure (Set.range b)) := by
  rw [Derivative.ideal_closure,← Set.range_comp,weight,Module.Basis.constr_range]
  rfl

theorem ideal_sup (k : Type) [CommRing k] (H A : Subgroup G) :
    ideal k (H ⊔ A) = ideal k H ⊔ ideal k A := by
  have he : H ⊔ A = Subgroup.closure ((H : Set G) ∪ A) := by
    rw [Subgroup.closure_union,Subgroup.closure_eq,Subgroup.closure_eq]
  rw [he,Derivative.ideal_closure,Set.image_union,Submodule.span_union]
  rfl

def J (k : Type) [CommRing k] (H : Subgroup G) (b : Fin n → G) : Submodule k[G] (Row k G n) :=
  (ideal k H).comap (weight k b)

theorem mem_J {x : Row k G n} : x ∈ J k H b ↔ weight k b x ∈ ideal k H := Iff.rfl

theorem J_mono (k : Type) [CommRing k] (b : Fin n → G) (i : H ≤ A) : J k H b ≤ J k A b :=
  fun _ hx => ideal_le k i hx

def q (k : Type) [CommRing k] (H : Subgroup G) (b : Fin n → G) :
    Row k G n →ₗ[k[G]] Pro.Rel k H :=
  (std k G n).constr ℕ (fun i => dr k H (b i))

theorem q_std (k : Type) [CommRing k] (H : Subgroup G) (b : Fin n → G) (i : Fin n) :
    q k H b (std k G n i) = dr k H (b i) :=
  (std k G n).constr_basis _ _ _

theorem q_val (k : Type) [CommRing k] (H : Subgroup G) (b : Fin n → G) (v : Row k G n) :
    (q k H b v).val = (ideal k H).mkQ (weight k b v) := by
  have he : (relImage k H ⊤).subtype.comp (q k H b) =
      (ideal k H).mkQ.comp (weight k b) := by
    apply (std k G n).ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,weight_std,q_std]
    rfl
  exact DFunLike.congr_fun he v

theorem q_ker (k : Type) [CommRing k] (H : Subgroup G) (b : Fin n → G) :
    (q k H b).ker = J k H b := by
  ext x
  rw [LinearMap.mem_ker,mem_J,← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,← q_val]
  exact ⟨fun h => by rw [h];rfl,fun h => Subtype.ext h⟩

end Parafree.Pro.Induce

end

/-!
## Finite free presentations of relative modules and transport to a subgroup
-/

noncomputable section

namespace Parafree.Pro.Induce

open Fractions Relative Translate
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {k : Type} [CommRing k] {n : ℕ} {b : Fin n → G}

def Covers (H : Subgroup G) (b : Fin n → G) : Prop :=
  H ⊔ Subgroup.closure (Set.range b) = ⊤

theorem q_surj (k : Type) [CommRing k] (h : Covers H b) : Function.Surjective (q k H b) := by
  intro y
  obtain ⟨z,hz,he⟩ := Submodule.mem_map.mp y.property
  have hm : z ∈ ideal k H ⊔ (weight k b).range := by rw [weight_range,← ideal_sup,h]; exact hz
  obtain ⟨r,hr,_,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hm
  refine ⟨x,Subtype.ext ?_⟩
  rw [q_val,← he,map_add,show (ideal k H).mkQ r = 0 from
    (Submodule.Quotient.mk_eq_zero _).mpr hr,zero_add]

theorem J_projective (k : Type) [CommRing k] (h : Covers H b)
    (hd : CategoryTheory.HasProjectiveDimensionLT (Bounds.asRep k G (Pro.Rel k H)) 2) :
    Module.Projective k[G] (J k H b) := by
  rw [← q_ker]
  exact (Dimension.projective_to_dimension _ (q_surj k h) inferInstance).mpr hd

theorem J_iso [Group.FG G] (h : Compatible e M) (hc : Covers H b)
    (hi : Function.Bijective (Derivative.toTop M H)) :
    DualIso M.ρ (J (ZMod p) H b) := by
  rw [← q_ker]
  exact Derivative.relative_iso h hi _ (q_surj _ hc)

theorem inside {a : Fin n → A} (i : H ≤ A)
    (he : H ⊔ Subgroup.closure (Set.range (A.subtype ∘ a)) = A) :
    Covers (H.subgroupOf A) a := by
  let L := H.subgroupOf A ⊔ Subgroup.closure (Set.range a)
  have he' : L.map A.subtype = A := by
    rw [show L = _ from rfl,Subgroup.map_sup,Subgroup.map_subgroupOf_eq_of_le i,
      MonoidHom.map_closure,← Set.range_comp]
    exact he
  apply top_unique
  intro x _
  have hx : x.val ∈ L.map A.subtype := he'.symm ▸ x.property
  obtain ⟨y,hy,hyx⟩ := hx
  exact (show y = x from Subtype.ext hyx) ▸ hy

theorem small_list (H : Subgroup G) (b : Fin n → G) :
    let A := H ⊔ Subgroup.closure (Set.range b)
    ∃ a : Fin n → A, A.subtype ∘ a = b ∧ Covers (H.subgroupOf A) a := by
  let A := H ⊔ Subgroup.closure (Set.range b)
  have i : Subgroup.closure (Set.range b) ≤ A := le_sup_right
  let a (j) : A := ⟨b j,i (Subgroup.subset_closure (Set.mem_range_self _))⟩
  exact ⟨a,rfl,inside (a := a) le_sup_left rfl⟩

end Parafree.Pro.Induce

end

/-!
## Changing a matrix of group-ring relations by a ring homomorphism
-/

noncomputable section

namespace Parafree.Pro.Induce

open Fractions Relative Translate
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {k : Type} [CommRing k] {n : ℕ} {b : Fin n → G}

section
variable {R S : Type} [Ring R] [Ring S]

def change (σ : R →+* S) : (Fin n → R) →ₛₗ[σ] (Fin n → S) where
  toFun x i := σ (x i)
  map_add' _ _ := funext (fun _ => map_add _ _ _)
  map_smul' _ _ := funext (fun _ => map_mul _ _ _)

theorem change_single (σ : R →+* S) (i : Fin n) (x : R) :
    change σ (Pi.single i x) = Pi.single i (σ x) := by
  funext j
  change σ (Pi.single (M := fun _ => R) i x j) = _
  by_cases h : j = i
  · subst j;rw [Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

end

variable {K : Type} [Group K] {l : Type} [CommRing l]

theorem change_std (σ : k[K] →+* l[G]) (i : Fin n) :
    change σ (std k K n i) = std l G n i := by
  simp only [std,Pi.basisFun_apply,change_single,map_one]

theorem weight_change (σ : k[K] →+* l[G]) (a : Fin n → K)
    (h : ∀ i, σ (difference k (a i)) = difference l (b i)) (v : Row k K n) :
    weight l b (change σ v) = σ (weight k a v) := by
  rw [← (std k K n).sum_repr v]
  simp only [map_sum,map_smulₛₗ,change_std,weight_std,smul_eq_mul,map_mul,h,RingHom.id_apply]

abbrev rowsIn (k : Type) [CommRing k] (A : Subgroup G) (n : ℕ) :
    Row k A n →ₛₗ[coeffMap k A.subtype] Row k G n := change _

theorem rowsIn_vec (k : Type) [CommRing k] (i : Fin n) (g : A) :
    rowsIn k A n (basisVec k i g) = basisVec k i g.val := by
  rw [rowsIn,basisVec,basisVec,change_single,coeffMap_vec]; rfl

theorem coeffMap_diff (k : Type) [CommRing k] (i : K →* G) (x : K) :
    coeffMap k i (difference k x) = difference k (i x) := by
  rw [difference,difference,map_sub,coeffMap_vec,map_one]

theorem rowsIn_mem {a : Fin n → A} {v : Row k A n}
    (h : v ∈ J k (H.subgroupOf A) a) :
    rowsIn k A n v ∈ J k H (A.subtype ∘ a) := by
  rw [mem_J,rowsIn,weight_change (b := A.subtype ∘ a) (coeffMap k A.subtype) a (fun i => coeffMap_diff k _ _)]
  rw [mem_J,ideal] at h
  generalize weight k a v = y at h ⊢
  induction h using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨x,hx,rfl⟩ := hv
    rw [coeffMap_diff]
    exact mem_ideal k (Subgroup.mem_subgroupOf.mp hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v w _ _ ih ik => rw [map_add]; exact Submodule.add_mem _ ih ik
  | smul r v _ ih => rw [smul_eq_mul,map_mul];exact ideal_mul k _ ih

end Parafree.Pro.Induce

end

/-!
## From local relations to a relative displacement
-/

noncomputable section

namespace Parafree.Pro.Induce

open Fractions Relative Translate
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {k : Type} [CommRing k] {n : ℕ} {b : Fin n → G}

variable {Y : Type} [AddCommGroup Y] [Module k[G] Y] {a : Fin n → A}

def resRows (A : Subgroup G) (f : Row k G n →ₗ[k[G]] Y) :
    Row k A n →ₗ[k[A]] Res k A.subtype Y where
  toFun x := Res.of k A.subtype (f (rowsIn k A n x))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' r x := by
    dsimp only [RingHom.id_apply]
    rw [map_smulₛₗ,map_smul,Res.smul]

theorem descend {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    {R : Type} [Ring R] [Module R U] [Module R V] [Module R W]
    (q : U →ₗ[R] V) (hq : Function.Surjective q) (f : U →ₗ[R] W) (h : q.ker ≤ f.ker) :
    ∃ l : V →ₗ[R] W, ∀ x, l (q x) = f x := by
  refine ⟨(q.ker.liftQ f h).comp (q.quotKerEquivOfSurjective hq).symm.toLinearMap,fun x => ?_⟩
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply,Submodule.liftQ_apply]

theorem factor (f : Row k G n →ₗ[k[G]] Y) (ha : Covers (H.subgroupOf A) a)
    (hz : ∀ x ∈ J k (H.subgroupOf A) a, f (rowsIn k A n x) = 0) :
    ∃ d : Displacement k A Y, (∀ x : A, x.val ∈ H → d.val x = 0) ∧
      ∀ i, d.val (a i) = f (std k G n i) := by
  have hk : (q k (H.subgroupOf A) a).ker ≤ (resRows A f).ker := by
    rw [q_ker]
    intro x hx
    apply LinearMap.mem_ker.mpr
    change Res.of k A.subtype (f (rowsIn k A n x)) = 0
    rw [hz x hx,map_zero]
  obtain ⟨l,hl⟩ := descend _ (q_surj k ha) _ hk
  let u := Res.of k A.subtype (X := Y)
  let c (x : A) := u.symm (l (dr k (H.subgroupOf A) x))
  have he (x : A) : u (c x) = l (dr k (H.subgroupOf A) x) := u.apply_symm_apply _
  refine ⟨⟨c,?_⟩,?_,?_⟩
  · intro x y
    apply u.injective
    rw [he,map_add,he,dr_mul,map_add,map_smul,← he y,Res.vec]
    rfl
  · intro x hx
    change c x = 0
    apply u.injective
    rw [he,dr_zero k (Subgroup.mem_subgroupOf.mpr hx),map_zero,map_zero]
  intro i
  change c (a i) = _
  apply u.injective
  rw [he,← q_std k (H.subgroupOf A) a,hl]
  change u (f (change (coeffMap k A.subtype) (std k A n i))) = _
  rw [change_std]

end Parafree.Pro.Induce

end

/-!
## Every relation is generated by translates of the local ones
-/

noncomputable section

namespace Parafree.Pro.Induce

open Fractions Relative Translate
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {k : Type} [CommRing k] {n : ℕ} {b : Fin n → G}

variable {Y : Type} [AddCommGroup Y] [Module k[G] Y] {a : Fin n → A}

theorem kill (i : H ≤ A) (d : Displacement k A Y) (hz : ∀ x : A, x.val ∈ H → d.val x = 0)
    (x : ideal k A) (hx : x.val ∈ ideal k H) : d.lift x = 0 := by
  let t := Submodule.inclusion (ideal_le k i)
  have he : d.lift.comp t = 0 := by
    apply ideal_ext k
    intro y
    change d.lift (delta k A (Subgroup.inclusion i y)) = 0
    rw [Displacement.lift_delta]
    exact hz (Subgroup.inclusion i y) y.property
  exact DFunLike.congr_fun he (⟨x.val,hx⟩ : ideal k H)

theorem induced_kernel (i : H ≤ A) (ha : Covers (H.subgroupOf A) a)
    (f : Row k G n →ₗ[k[G]] Y)
    (hz : ∀ x ∈ J k (H.subgroupOf A) a, f (rowsIn k A n x) = 0) :
    J k H (A.subtype ∘ a) ≤ f.ker := by
  obtain ⟨d,h0,he⟩ := factor f ha hz
  let t := (std k G n).constr ℕ (fun j => delta k A (a j))
  have ht (j) : t (std k G n j) = delta k A (a j) := (std k G n).constr_basis _ _ _
  have hf : d.lift.comp t = f := by
    apply (std k G n).ext
    intro j
    rw [LinearMap.comp_apply,ht,Displacement.lift_delta,he]
  have hw : (ideal k A).subtype.comp t = weight k (A.subtype ∘ a) := by
    apply (std k G n).ext
    intro j
    rw [LinearMap.comp_apply,ht,weight_std]
    rfl
  intro x hx
  rw [mem_J,← hw] at hx
  rw [LinearMap.mem_ker,← hf,LinearMap.comp_apply]
  exact kill i d h0 _ hx

theorem span_J (k : Type) [CommRing k] (i : H ≤ A) (ha : Covers (H.subgroupOf A) a) :
    J k H (A.subtype ∘ a) =
      Submodule.span k[G] (rowsIn k A n '' (J k (H.subgroupOf A) a : Set (Row k A n))) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · let U := Submodule.span k[G] (rowsIn k A n '' (J k (H.subgroupOf A) a : Set (Row k A n)))
    change _ ≤ U
    rw [← Submodule.ker_mkQ U]
    exact induced_kernel i ha _ (fun x hx =>
      (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.subset_span ⟨x,hx,rfl⟩))
  rintro _ ⟨x,hx,rfl⟩
  exact rowsIn_mem hx

end Parafree.Pro.Induce

end
