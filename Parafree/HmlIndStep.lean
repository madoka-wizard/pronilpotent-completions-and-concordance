module

public import Parafree.HmlIndSpan
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Ground-linear projection to the syzygies and extension by a transversal
-/

noncomputable section

namespace Parafree.Pro.Induce

open Fractions Relative Translate
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {k : Type} [CommRing k] {n : ℕ} {b : Fin n → G}

theorem J_retract (k : Type) [CommRing k] (h : Covers H b) :
    ∃ r : Row k G n →ₗ[k] J k H b, ∀ x : J k H b, r x.val = x := by
  let _ := rel_ground_projective k H
  let f := (q k H b).restrictScalars k
  obtain ⟨s,hs⟩ := Module.projective_lifting_property f LinearMap.id (q_surj k h)
  let r := LinearMap.id - s.comp f
  have hr (x : Row k G n) : r x ∈ J k H b := by
    rw [← q_ker,LinearMap.mem_ker]
    change f (x - s (f x)) = 0
    rw [map_sub,show f (s (f x)) = f x from DFunLike.congr_fun hs _,sub_self]
  refine ⟨{ toFun := fun x => ⟨r x,hr x⟩
            map_add' := fun x y => Subtype.ext (map_add r _ _)
            map_smul' := fun a x => Subtype.ext (map_smul r _ _) },fun x => ?_⟩
  have hx : f x.val = 0 := LinearMap.mem_ker.mp (show x.val ∈ (q k H b).ker by
    rw [q_ker]; exact x.property)
  apply Subtype.ext
  change x.val - s (f x.val) = x.val
  rw [hx,map_zero,sub_zero]

variable {Y : Type} [AddCommGroup Y] [Module k Y] [Module k[G] Y] [IsScalarTower k k[G] Y]

theorem rowsIn_smul (A : Subgroup G) (r : k) (v : Row k A n) :
    rowsIn k A n (r • v) = r • rowsIn k A n v := by
  rw [← IsScalarTower.algebraMap_smul k[A] r,map_smulₛₗ,coeffMap_cast,
    IsScalarTower.algebraMap_smul]

def extendRows (f : Row k A n →ₗ[k] Y) : Row k G n →ₗ[k] Y :=
  from_basis (fun i g => unitVec k (QuotientGroup.mk g : G ⧸ A).out •
    f (basisVec k i (tail A g)))

theorem extendRows_move (f : Row k A n →ₗ[k] Y) (g : G) (v : Row k A n) :
    extendRows f (unitVec k g • rowsIn k A n v) =
      unitVec k (QuotientGroup.mk g : G ⧸ A).out • f (unitVec k (tail A g) • v) := by
  refine on_basis k A n (fun v => extendRows f (unitVec k g • rowsIn k A n v) =
    unitVec k (QuotientGroup.mk g : G ⧸ A).out • f (unitVec k (tail A g) • v)) ?_ ?_ ?_ ?_ v
  · simp
  · intro x y hx hy
    rw [map_add,smul_add,map_add,hx,hy,smul_add,map_add,smul_add]
  · intro c x hx
    rw [rowsIn_smul,scalar_swap,map_smul,hx,scalar_swap c _ x,map_smul f c,scalar_swap]
  intro i x
  rw [rowsIn_vec,basis_move,extendRows,from_basis_apply,QuotientGroup.mk_mul_of_mem g x.property,
    tail_mul,basis_move]

end Parafree.Pro.Induce

end

/-!
## Linearity on the span of the induced relations
-/

noncomputable section

namespace Parafree.Pro.Induce

open Fractions Relative Translate
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {k : Type} [CommRing k] {n : ℕ} {b : Fin n → G}

variable {Y : Type} [AddCommGroup Y] [Module k Y] [Module k[G] Y] [IsScalarTower k k[G] Y]
  {a : Fin n → A}

theorem extendRows_map (ha : Covers (H.subgroupOf A) a)
    (f : J k (H.subgroupOf A) a →ₗ[k[A]] Res k A.subtype Y) :
    ∃ l : Row k G n →ₗ[k] Y,
      ∀ (v : J k (H.subgroupOf A) a) (r : k[G]),
        l (r • rowsIn k A n v.val) = r • (Res.of k A.subtype).symm (f v) := by
  obtain ⟨r,hr⟩ := J_retract k ha
  let u := Res.of k A.subtype (X := Y)
  let t := (Res.base k A.subtype (X := Y)).symm.toLinearMap.comp ((f.restrictScalars k).comp r)
  have ht (x : J k (H.subgroupOf A) a) : t x.val = u.symm (f x) := by
    change u.symm (f (r x.val)) = _
    rw [hr]
  refine ⟨extendRows t,fun v x => ?_⟩
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change extendRows t (unitVec k g • rowsIn k A n v.val) = unitVec k g • u.symm (f v)
    rw [extendRows_move]
    have he (z : A) : t (unitVec k z • v.val) = unitVec k z.val • u.symm (f v) := by
      change t (unitVec k z • v : J k (H.subgroupOf A) a).val = _
      rw [ht,map_smul]
      apply u.injective
      rw [u.apply_symm_apply]
      exact Res.vec (k := k) (X := Y) (i := A.subtype) z (u.symm (f v))
    rw [he,← mul_smul,← unitVec_mul,rep_tail]
  | add x y hx hy => rw [add_smul,map_add,hx,hy,add_smul]
  | smul s x hx => rw [smul_assoc,map_smul,hx,smul_assoc]

theorem extend_linear (i : H ≤ A) (ha : Covers (H.subgroupOf A) a)
    (f : J k (H.subgroupOf A) a →ₗ[k[A]] Res k A.subtype Y) :
    ∃ l : J k H (A.subtype ∘ a) →ₗ[k[G]] Y,
      ∀ v : J k (H.subgroupOf A) a,
        l ⟨rowsIn k A n v.val,rowsIn_mem v.property⟩ = (Res.of k A.subtype).symm (f v) := by
  obtain ⟨l,hl⟩ := extendRows_map ha f
  have he (x : Row k G n) (hx : x ∈ J k H (A.subtype ∘ a)) :
      ∀ r : k[G], l (r • x) = r • l x := by
    rw [span_J k i ha] at hx
    induction hx using Submodule.span_induction with
    | mem _ hv =>
      obtain ⟨x,hx,rfl⟩ := hv
      let v : J k (H.subgroupOf A) a := ⟨x,hx⟩
      have hh := hl v 1
      rw [one_smul,one_smul] at hh
      intro r
      exact (hl v r).trans (congrArg (fun y : Y => r • y) hh.symm)
    | zero => intro r; rw [smul_zero,map_zero,smul_zero]
    | add x y _ _ ih ik => intro r; rw [smul_add,map_add,ih,ik,map_add,smul_add]
    | smul s x _ ih => intro r;rw [← mul_smul,ih,ih,mul_smul]
  refine ⟨{ toFun := fun x => l x.val
            map_add' := fun x y => map_add l x.val y.val
            map_smul' := fun r x => he _ x.property r },fun v => ?_⟩
  have hh := hl v 1
  rw [one_smul,one_smul] at hh
  exact hh

end Parafree.Pro.Induce

end

/-!
## Induction preserves projectivity of these kernels
-/

noncomputable section

namespace Parafree.Pro.Induce

open Fractions Relative Translate
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {k : Type} [CommRing k] {n : ℕ} {b : Fin n → G}

variable {a : Fin n → A}

def smallRow (k : Type) [CommRing k] (H : Subgroup G) (a : Fin n → A) :
    J k (H.subgroupOf A) a →ₗ[k[A]] Res k A.subtype (J k H (A.subtype ∘ a)) where
  toFun x := Res.of k A.subtype ⟨rowsIn k A n x.val,rowsIn_mem x.property⟩
  map_add' x y := by
    rw [← map_add]
    exact congrArg (Res.of k A.subtype) (Subtype.ext (map_add _ _ _))
  map_smul' r x := by
    dsimp only [RingHom.id_apply]
    rw [Res.smul]
    exact congrArg (Res.of k A.subtype) (Subtype.ext (map_smulₛₗ _ _ _))

theorem induction_J (i : H ≤ A) (ha : Covers (H.subgroupOf A) a)
    (P : J k H (A.subtype ∘ a) → Prop)
    (hm : ∀ v : J k (H.subgroupOf A) a, P ⟨rowsIn k A n v.val,rowsIn_mem v.property⟩)
    (hz : P 0) (hadd : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (r : k[G]) x, P x → P (r • x)) :
    ∀ x, P x := by
  rintro ⟨x,hx⟩
  have ht := hx
  rw [span_J k i ha] at ht
  revert hx
  induction ht using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨x,hx,rfl⟩ := hv
    exact fun _ => hm ⟨x,hx⟩
  | zero => exact fun _ => hz
  | add x y hx hy ih ik =>
    rw [← span_J k i ha] at hx hy
    exact fun _ => hadd _ _ (ih hx) (ik hy)
  | smul s x hx ih =>
    rw [← span_J k i ha] at hx
    exact fun _ => hs _ _ (ih hx)

theorem projective (i : H ≤ A) (ha : Covers (H.subgroupOf A) a)
    (hp : Module.Projective k[A] (J k (H.subgroupOf A) a)) :
    Module.Projective k[G] (J k H (A.subtype ∘ a)) := by
  apply Module.Projective.of_lifting_property''
  intro p h
  obtain ⟨f,hf⟩ := Module.projective_lifting_property (Res.map A.subtype p)
    (smallRow k H a) (Res.surj _ h)
  obtain ⟨l,hl⟩ := extend_linear i ha f
  refine ⟨l,LinearMap.ext (induction_J i ha (fun x => p (l x) = x) ?_ ?_ ?_ ?_)⟩
  · intro v
    rw [hl]
    exact (Res.of k A.subtype).injective (DFunLike.congr_fun hf v)
  · rw [map_zero,map_zero]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]
  intro r x hx
  rw [map_smul,map_smul,hx]

end Parafree.Pro.Induce

end

/-!
## Descent and extension of the two dual conditions across induction
-/

noncomputable section

namespace Parafree.Pro.Induce

open Fractions Relative Translate
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {k : Type} [CommRing k] {n : ℕ} {b : Fin n → G}

variable {D : Type} [DivisionRing D] {ρ : k[G] →+* D} {a : Fin n → A}

def smallDual (H : Subgroup G) (a : Fin n → A) (f : J k H (A.subtype ∘ a) →ₛₗ[ρ] D) :
    J k (H.subgroupOf A) a →ₛₗ[ρ.comp (coeffMap k A.subtype)] D where
  toFun x := f ⟨rowsIn k A n x.val,rowsIn_mem x.property⟩
  map_add' x y := by
    let j (v : J k (H.subgroupOf A) a) : J k H (A.subtype ∘ a) :=
      ⟨rowsIn k A n v.val,rowsIn_mem v.property⟩
    exact (congrArg f (show j (x+y) = j x + j y from
      Subtype.ext (map_add (rowsIn k A n) x.val y.val))).trans (map_add _ _ _)
  map_smul' r x := by
    let j (v : J k (H.subgroupOf A) a) : J k H (A.subtype ∘ a) :=
      ⟨rowsIn k A n v.val,rowsIn_mem v.property⟩
    exact (congrArg f (show j (r • x) = coeffMap k A.subtype r • j x from
      Subtype.ext (map_smulₛₗ (rowsIn k A n) r x.val))).trans (map_smulₛₗ _ _ _)

theorem dual_iso (i : H ≤ A) (ha : Covers (H.subgroupOf A) a)
    (h : DualIso (ρ.comp (coeffMap k A.subtype)) (J k (H.subgroupOf A) a)) :
    DualIso ρ (J k H (A.subtype ∘ a)) := by
  constructor
  · intro f
    obtain ⟨l,hl⟩ := h.1 (smallDual H a f)
    obtain ⟨L,hL⟩ := row_extend l
    let t := L.comp (row ρ (β := Fin n))
    refine ⟨t,induction_J i ha (fun x => t x.val = f x) ?_ ?_ ?_ ?_⟩
    · intro v
      exact (hL v.val).trans (hl v)
    · change t 0 = f 0
      rw [map_zero,map_zero]
    · intro x y hx hy
      change t (x.val + y.val) = f (x+y)
      rw [map_add,map_add,hx,hy]
    intro r x hx
    change t (r • x.val) = f (r • x)
    rw [map_smulₛₗ,map_smulₛₗ,hx]
  intro f hf x
  let l : Row k A n →ₛₗ[ρ.comp (coeffMap k A.subtype)] D :=
    { toFun := fun v => f (rowsIn k A n v)
      map_add' := fun x y => by rw [map_add,map_add]
      map_smul' := fun r x => by rw [map_smulₛₗ,map_smulₛₗ];rfl }
  have hz := h.2 l (fun v hv => hf _ (rowsIn_mem hv))
  have he : f = 0 := by
    apply (std k G n).ext
    intro j
    have hh : f (change (coeffMap k A.subtype) (std k A n j)) = 0 := hz _
    rw [change_std] at hh
    exact hh
  rw [he];rfl

end Parafree.Pro.Induce

end

/-!
## Projectivity and the full scalar extension for each finite stage
-/

noncomputable section

namespace Parafree.Pro.Induce

open Fractions Relative Translate
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {k : Type} [CommRing k] {n : ℕ} {b : Fin n → G}

open Frame

theorem finite_step {X S : Set G} (h : Compatible e M) (hX : BasisOn M X)
    (hb : Determines M S (Subgroup.closure (Set.range b)))
    (hf : H.FG) (hc : Determines M X H) (hi : S ⊆ H) :
    (∀ (k : Type) [CommRing k], Module.Projective k[G] (J k H b)) ∧
    DualIso M.ρ (J (ZMod p) H b) := by
  let B := Subgroup.closure (Set.range b)
  let A := H ⊔ B
  have i : H ≤ A := le_sup_left
  have hB : B.FG := (Subgroup.fg_iff _).mpr ⟨_,rfl,Set.finite_range _⟩
  let _ := (Group.fg_iff_subgroup_fg A).mpr (hf.sup hB)
  obtain ⟨a,he,ha⟩ := small_list H b
  have hv := hX.join_iso hc hb hi
  have hA := h.restrict A.subtype A.subtype_injective
  constructor
  · intro k _
    suffices Module.Projective k[G] (J k H (A.subtype ∘ a)) by rwa [he] at this
    exact projective i ha (J_projective k ha (relative_pd k hA (fg_inside hf i) hv))
  suffices DualIso M.ρ (J (ZMod p) H (A.subtype ∘ a)) by rwa [he] at this
  exact dual_iso i ha (J_iso hA ha hv)

end Parafree.Pro.Induce

end
