module

public import Parafree.HmlLemmaThree
public import Parafree.HmlBandUniform
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Simultaneous lifting of coordinate vectors by duality
-/

noncomputable section

namespace Parafree.Fractions.Syzygy

universe u v w z

open Submodule

variable {R : Type u} [Ring R] {D : Type v} [DivisionRing D] {ρ : R →+* D}
  {ι : Type w} {κ : Type z} {K : Subfield D} {f : (κ → R) →ₗ[R] (ι → R)}


def Lifts (ρ : R →+* D) (K : Subfield D) (f : (κ → R) →ₗ[R] (ι → R))
    (v : ι → D) (w : κ → D) : Prop :=
  (∀ i, w i ∈ K) ∧ ∀ (l : (κ → D) →ₗ[K] K) (u : (ι → D) →ₗ[D] D),
    (∀ y : κ → R, (l (row ρ y)).val = u (row ρ (f y))) → (l w).val = u v

variable {v v' : ι → D} {w w' : κ → D}

theorem Lifts.zero : Lifts ρ K f 0 0 :=
  ⟨fun _ => zero_mem _,fun l u _ => by rw [map_zero,map_zero];rfl⟩

theorem Lifts.add (h : Lifts ρ K f v w) (h' : Lifts ρ K f v' w') :
    Lifts ρ K f (v+v') (w+w') :=
  ⟨fun i => add_mem (h.1 i) (h'.1 i),fun l u hl => by
    rw [map_add,map_add,Subfield.coe_add,h.2 l u hl,h'.2 l u hl]⟩

theorem Lifts.smul (h : Lifts ρ K f v w) (a : K) :
    Lifts ρ K f (a.val • v) (a.val • w) := by
  refine ⟨fun i => mul_mem a.property (h.1 i),fun l u hl => ?_⟩
  change (l (a • w)).val = u (a.val • v)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,Subfield.coe_mul,h.2 l u hl]

theorem Lifts.sum {α : Type*} (s : Finset α) (a : α → ι → D) (b : α → κ → D)
    (h : ∀ i, Lifts ρ K f (a i) (b i)) :
    Lifts ρ K f (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact .zero
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

theorem exists_lift (hk : ρ.range ≤ K.toSubring)
    (hv : v ∈ span K (row ρ '' (LinearMap.range f : Set _))) :
    ∃ w, Lifts ρ K f v w := by
  induction hv using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨_,⟨y,rfl⟩,rfl⟩ := hv
    exact ⟨row ρ y,fun i => hk ⟨_,rfl⟩,fun l u hl => hl y⟩
  | zero => exact ⟨_,.zero⟩
  | add v w _ _ ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ik
    exact ⟨_,ha.add hb⟩
  | smul a v _ ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨_,hw.smul a⟩

theorem lift_rows [Finite ι] (hk : ρ.range ≤ K.toSubring) (h : DualDense ρ (LinearMap.range f)) :
    ∃ η : (ι → R) →ₛₗ[ρ] (κ → D), ∀ x, Lifts ρ K f (row ρ x) (η x) := by
  classical
  let _ := Fintype.ofFinite ι
  let e (i : ι) := (Pi.single i 1 : ι → R)
  choose w hw using fun i => exists_lift hk (h.span K hk (e i))
  let η : (ι → R) →ₛₗ[ρ] (κ → D) :=
    { toFun := fun x => ∑ i, ρ (x i) • w i
      map_add' := by intro x y; simp only [Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_smul,Finset.smul_sum] }
  refine ⟨η,fun x => ?_⟩
  have he := congrArg (row ρ) (row_decomp x)
  rw [map_sum] at he
  simp only [map_smulₛₗ (row ρ)] at he
  rw [← he]
  exact Lifts.sum Finset.univ _ _ (fun i => (hw i).smul ⟨ρ (x i),hk ⟨_,rfl⟩⟩)

end Parafree.Fractions.Syzygy

end

/-!
## Residual syzygies have coefficients in the division closure
-/

noncomputable section

namespace Parafree.Fractions.Syzygy

universe u v w z

open Submodule

variable {R : Type u} [Ring R] {D : Type v} [DivisionRing D] {ρ : R →+* D}
  {ι : Type w} {κ : Type z} {K : Subfield D} {f : (κ → R) →ₗ[R] (ι → R)}


theorem separator [Finite ι] (hk : ρ.range ≤ K.toSubring)
    (h : DualOnto ρ (LinearMap.range f)) (l : (κ → D) →ₗ[K] K)
    (hl : ∀ v ∈ span K (row ρ '' (f.ker : Set (κ → R))), l v = 0) :
    ∃ u : (ι → D) →ₗ[D] D, ∀ y, (l (row ρ y)).val = u (row ρ (f y)) := by
  let g : (κ → R) →ₛₗ[ρ] D :=
    { toFun := fun y => (l (row ρ y)).val
      map_add' := by intro x y; rw [map_add,map_add]; rfl
      map_smul' := by
        intro a y
        rw [map_smulₛₗ (row ρ)]
        let r : K := ⟨ρ a,hk ⟨a,rfl⟩⟩
        have he : ρ a • row ρ y = r • row ρ y := rfl
        rw [he,map_smul]
        rfl }
  have hg : f.rangeRestrict.ker ≤ g.ker := by
    intro x hx
    have hu : x ∈ f.ker := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    change (l (row ρ x)).val = 0
    rw [hl _ (subset_span ⟨x,hu,rfl⟩)]
    rfl
  obtain ⟨a,ha⟩ := DScalar.descend (g := f.rangeRestrict) (by
    rintro ⟨x,y,rfl⟩
    exact ⟨y,rfl⟩) g hg
  obtain ⟨u,hu⟩ := h.extend a
  exact ⟨u,fun y => (ha y).symm.trans (hu (f.rangeRestrict y)).symm⟩

theorem contraction [Finite ι] (hk : ρ.range ≤ K.toSubring) (h : DualIso ρ (LinearMap.range f)) :
    ∃ η : (ι → R) →ₛₗ[ρ] (κ → D), (∀ x i, η x i ∈ K) ∧
      ∀ y, (row (β := κ) ρ - η.comp f) y ∈ span K (row ρ '' (f.ker : Set (κ → R))) := by
  obtain ⟨η,hη⟩ := lift_rows hk h.2
  refine ⟨η,fun x => (hη x).1,fun y => ?_⟩
  by_contra hn
  obtain ⟨l,hl,hne⟩ := functional_not_mem hn
  obtain ⟨u,hu⟩ := separator hk h.1 l hl
  apply hne
  rw [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,sub_eq_zero]
  exact Subtype.ext ((hu y).trans ((hη (f y)).2 l u hu).symm)

end Parafree.Fractions.Syzygy

end

/-!
## Uniform control of a semilinear map on finitely generated submodules
-/

noncomputable section

namespace Parafree.Pro.Band

universe u v w z

open Fractions Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {T : Tower G} {S : System T M} {m : ℕ} {A : Family M.act} {L : Window S m}
  {g t : G} {x y : M.D} {a b : ℤ}

variable {R : Prepared L A} {ι : Type v} {κ : Type w}


variable {η : (ι → GroupRing G p) →ₛₗ[M.ρ] (κ → M.D)}

theorem plan_map [Finite ι] [Finite κ] (h : ∀ x j, η x j ∈ hull M.act ⊤) :
    Plan M (fun C => ∀ x j, Admissible C.R (η x j)) := by
  classical
  let _ := Fintype.ofFinite ι
  let e (i : ι) := (Pi.single i 1 : ι → GroupRing G p)
  let c (z : ι × κ) := η (e z.1) z.2
  refine ⟨Set.range c,Set.finite_range _,?_,fun C hc x j => ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact h _ _
  have he := congrArg η (row_decomp x)
  rw [map_sum] at he
  simp only [map_smulₛₗ η] at he
  rw [← he,Finset.sum_apply]
  suffices hh : ∀ s : Finset ι, Admissible C.R (∑ i ∈ s, (M.ρ (x i) • η (e i)) j) from hh _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hc _ (Set.mem_range_self (i,j))).scale (x i)).add ih

theorem bounded_map [Finite κ] (h : ∀ x j, Admissible R (η x j))
    {B : Submodule (GroupRing L.W.char.ker p) (Local L (ι → GroupRing G p))}
    (hb : B.FG) :
    ∃ c : ℤ, ∀ x : ι → GroupRing G p, Res.of (ZMod p) (Root L) x ∈ B →
      ∀ j, Vanish R c (η x j) := by
  obtain ⟨E,hf,rfl⟩ := Submodule.fg_def.mp hb
  let _ : Finite E := hf
  let a (v : Local L (ι → GroupRing G p)) := η ((Res.of (ZMod p) (Root L)).symm v)
  obtain ⟨c,hc⟩ := common (Q := fun z : E × κ => fun b => Vanish R b (a z.1.val z.2))
    (fun z d e hde h' => h'.mono hde) (fun z => (h _ _).bounded)
  refine ⟨c,fun x hx => ?_⟩
  generalize he : Res.of (ZMod p) (Root L) x = v at hx
  suffices hh : ∀ j, Vanish R c (a v j) by rw [← he] at hh; exact hh
  clear he x
  induction hx using Submodule.span_induction with
  | mem v hv => exact fun j => hc (⟨v,hv⟩,j)
  | zero =>
    intro j
    unfold a
    rw [map_zero,map_zero,Pi.zero_apply]
    exact .zero
  | add v w _ _ ih ik =>
    intro j
    unfold a
    rw [map_add,map_add,Pi.add_apply]
    exact (ih j).add (ik j)
  | smul r v _ ih =>
    intro j
    have hh := (ih j).linear r
    change Vanish _ _ (η (coeffMap (ZMod p) (Root L) r •
      (Res.of (ZMod p) (Root L)).symm v) j)
    rw [map_smulₛₗ η,Pi.smul_apply]
    exact hh

end Parafree.Pro.Band

end

/-!
## Finite presentations from controlled lifts of generators and relations
-/

noncomputable section

namespace Parafree.Pro.Band

universe u v w z

open Submodule

def FiniteMatrix (R : Type u) [Ring R] (X : Type v) [AddCommGroup X] [Module R X] : Prop :=
  ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] X), Function.Surjective f ∧ f.ker.FG

theorem finite_matrix {R : Type u} [Ring R] {X : Type v} [AddCommGroup X] [Module R X]
    {Y : Type w} [AddCommGroup Y] [Module R Y] {Z : Type z} [AddCommGroup Z] [Module R Z]
    (q : X →ₗ[R] Z) (p : Y →ₗ[R] X) (hq : ∀ y, q (p y) = 0)
    (hp : Module.Projective R X)
    {B : Submodule R X} (hb : B.FG) (hs : ∀ z, ∃ x ∈ B, q x = z)
    {C : Submodule R Y} (hc : C.FG)
    (hl : ∀ x ∈ B, q x = 0 → ∃ y ∈ C, p y = x) : FiniteMatrix R Z := by
  have hf := Module.Finite.iff_fg.mpr hb
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' R B
  let j := B.subtype.comp f
  let u := q.comp j
  have hu : Function.Surjective u := by
    intro z
    obtain ⟨x,hx,rfl⟩ := hs z
    obtain ⟨v,hv⟩ := hf ⟨x,hx⟩
    exact ⟨v,congrArg q (congrArg Subtype.val hv)⟩
  obtain ⟨r,hr⟩ := Module.projective_lifting_property u q hu
  let l := LinearMap.id - r.comp j
  have he (x : X) : u (r x) = q x := DFunLike.congr_fun hr x
  have eq : u.ker = LinearMap.range l ⊔ C.map (r.comp p) := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · intro v hv
      obtain ⟨y,hy,hy'⟩ := hl (j v) (f v).property hv
      exact mem_sup.mpr ⟨l v,⟨v,rfl⟩,r (j v),⟨y,hy,congrArg r hy'⟩,sub_add_cancel _ _⟩
    · rintro _ ⟨v,rfl⟩
      change u (v - r (j v)) = 0
      rw [map_sub,he]
      exact sub_self _
    rintro _ ⟨y,_,rfl⟩
    exact (he _).trans (hq _)
  refine ⟨n,u,hu,?_⟩
  rw [eq]
  exact (Module.Finite.iff_fg.mp (Module.Finite.range l)).sup (hc.map _)

end Parafree.Pro.Band

end

/-!
## Compressing a finite presentation to the kernel of a character
-/

noncomputable section

namespace Parafree.Pro.Band

universe u v w z

open Fractions Relative
open scoped MonoidAlgebra

variable {G : Type} [Group G] {p : ℕ} {M : Model G p}
  {T : Tower G} {S : System T M} {m : ℕ} {A : Family M.act} {L : Window S m}
  {g t : G} {x y : M.D} {a b : ℤ}

variable {R : Prepared L A} {ι : Type v} {κ : Type w}


theorem local_projective {X : Type} [AddCommGroup X] [Module (GroupRing G p) X]
    (hp : Module.Projective (GroupRing G p) X) :
    Module.Projective (GroupRing L.W.char.ker p) (Local L X) := by
  have hh := Dimension.restrict_projective L.W.char.ker
    (Dimension.restrict_projective (T.H m) hp)
  exact Module.Projective.of_equiv'
    (Res.flatten (ZMod p) (T.H m).subtype L.W.char.ker.subtype X)

theorem compression {X : Type} [AddCommGroup X] [Module (GroupRing G p) X]
    {α : Type} [Group.FG G] [Nontrivial G] {e : G →* P α}
    (h : Compatible e M) {n : ℕ} (q : (Fin n → GroupRing G p) →ₗ[GroupRing G p] X)
    (hq : Function.Surjective q) (hk : q.ker.FG) (hi : DualIso M.ρ q.ker) :
    ∃ C : Setup M, FiniteMatrix (GroupRing C.L.W.char.ker p) (Local C.L X) := by
  classical
  have hh : M.ρ.range ≤ (hull M.act ⊤).toSubring := by
    rintro _ ⟨r,rfl⟩
    exact (terms M h.prime r).mem_hull (Set.Subset.refl _)
  obtain ⟨d,f,hf⟩ := (Submodule.fg_iff_exists_fin_linearMap _ _).mp hk
  have hd : DualIso M.ρ (LinearMap.range f) := hf.symm ▸ hi
  obtain ⟨η,hη,he⟩ := Syzygy.contraction hh hd
  have h₀ := fit_linear (J := q.ker) (row M.ρ) (hi.2.span _ hh)
  have h₁ := fit_linear (J := f.ker) (row M.ρ - η.comp f) he
  obtain ⟨C,⟨a,ha⟩,⟨b,hb⟩,hc⟩ := (h₀.and (h₁.and (plan_map hη))).obtain_setup h
  obtain ⟨B,hB,hB'⟩ := finite_band C.R (Fin n) a
  obtain ⟨w,hw⟩ := bounded_map hc hB
  obtain ⟨U,hU,hU'⟩ := finite_band C.R (Fin d) (max b w)
  have hqf (y) : q (f y) = 0 := LinearMap.mem_ker.mp (hf ▸ LinearMap.mem_range_self f y)
  let i := Root C.L
  refine ⟨C,finite_matrix (Res.map i q) (Res.map i f) ?_
    (local_projective (L := C.L) (by infer_instance)) hB ?_ hU ?_⟩
  · intro y
    obtain ⟨v,rfl⟩ := Res.of_onto (ZMod p) i y
    rw [Res.map_of,Res.map_of,hqf,map_zero]
  · intro z
    obtain ⟨v,rfl⟩ := Res.of_onto (ZMod p) i z
    obtain ⟨x,rfl⟩ := hq v
    obtain ⟨j,hj,hj'⟩ := ha x
    refine ⟨_,hB' (x-j) (fun k => ?_),?_⟩
    · rw [Pi.sub_apply,map_sub]
      exact hj' k
    rw [Res.map_of,map_sub,LinearMap.mem_ker.mp hj,sub_zero]
  intro z hz hqz
  obtain ⟨x,rfl⟩ := Res.of_onto (ZMod p) i z
  have hx : x ∈ q.ker := hqz
  rw [← hf] at hx
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨j,hj,hj'⟩ := hb y
  refine ⟨_,hU' (y-j) (fun k => ?_),?_⟩
  · have hs := ((hj' k).mono (le_max_left b w)).add
      ((hw (f y) hz k).mono (le_max_right b w))
    change Vanish _ _ (M.ρ (y k) - η (f y) k - M.ρ (j k) + η (f y) k) at hs
    rw [Pi.sub_apply,map_sub]
    rw [sub_right_comm,sub_add_cancel] at hs
    exact hs
  rw [Res.map_of,map_sub,LinearMap.mem_ker.mp hj,sub_zero]

end Parafree.Pro.Band

end
