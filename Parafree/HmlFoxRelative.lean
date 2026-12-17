module

public import Parafree.HmlBandResolution
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Free derivatives and passage to the quotient by relators
-/

noncomputable section

namespace Parafree.Pro.Fox

universe u v w

open Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {k : Type v} [CommRing k] {n : ℕ}
  {X : Type w} [AddCommGroup X] [Module k[G] X]
  {π : FreeGroup (Fin n) →* G}


theorem word_derivative (k : Type v) [CommRing k] (π : FreeGroup (Fin n) →* G)
    {Y : Type w} [AddCommGroup Y] [Module k[G] Y] (e : Fin n → Y) :
    ∃ d : FreeGroup (Fin n) → Y, (∀ i, d (FreeGroup.of i) = e i) ∧
      ∀ a b, d (a*b) = d a + unitVec k (π a) • d b := by
  let v : Fin n → Aff k G Y := fun i => ⟨Multiplicative.ofAdd (e i),π (FreeGroup.of i)⟩
  let f := FreeGroup.lift v
  have he : (direction k G Y).comp f = π := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,show f (FreeGroup.of i) = v i from FreeGroup.lift_apply_of]
    rfl
  refine ⟨fun a => transVec (f a),fun i => ?_,fun a b => ?_⟩
  · dsimp only
    rw [show f (FreeGroup.of i) = v i from FreeGroup.lift_apply_of];rfl
  dsimp only
  rw [map_mul,trans_mul,show (f a).right = π a from DFunLike.congr_fun he a]

theorem graph_map (d : FreeGroup (Fin n) → X)
    (hd : ∀ a b, d (a*b) = d a + unitVec k (π a) • d b) :
    ∃ f : FreeGroup (Fin n) →* Aff k G X, ∀ a, transVec (f a) = d a ∧ (f a).right = π a := by
  let v : FreeGroup (Fin n) → Aff k G X := fun a => ⟨Multiplicative.ofAdd (d a),π a⟩
  have hv : ∀ a b, v (a*b) = v a * v b := by
    intro a b
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (hd a b)) (map_mul π _ _)
  exact ⟨MonoidHom.mk' v hv,fun _ => ⟨rfl,rfl⟩⟩

theorem descend (hs : Function.Surjective π) {T : Set (FreeGroup (Fin n))}
    (hk : Subgroup.normalClosure T = π.ker)
    (d : FreeGroup (Fin n) → X) (hd : ∀ a b, d (a*b) = d a + unitVec k (π a) • d b)
    (hT : ∀ t ∈ T, d t = 0) :
    ∃ l : ideal k (⊤ : Subgroup G) →ₗ[k[G]] X,
      ∀ a, l (delta k ⊤ ⟨π a,Subgroup.mem_top _⟩) = d a := by
  obtain ⟨f,hf⟩ := graph_map (π := π) d hd
  have h : π.ker ≤ f.ker := by
    rw [← hk]
    apply Subgroup.normalClosure_le_normal
    intro t ht
    have hu : t ∈ π.ker := hk ▸ Subgroup.subset_normalClosure ht
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective ((hf t).1.trans (hT t ht)))
      ((hf t).2.trans hu)
  let l := π.liftOfSurjective hs ⟨f,h⟩
  have he (a) : l (π a) = f a := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hr (g : G) : (l g).right = g := by
    obtain ⟨a,rfl⟩ := hs g
    rw [he];exact (hf a).2
  let D : Displacement k (⊤ : Subgroup G) X :=
    { val := fun g => transVec (l g.val)
      mul := fun a b => by rw [Subgroup.coe_mul,map_mul,trans_mul,hr] }
  refine ⟨D.lift,fun a => ?_⟩
  rw [Displacement.lift_delta]
  change transVec (l (π a)) = d a
  rw [he];exact (hf a).1

end Parafree.Pro.Fox

end

/-!
## A finite matrix presentation of the augmentation ideal
-/

noncomputable section

namespace Parafree.Pro.Fox

universe u v w

open Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {k : Type v} [CommRing k] {n : ℕ}
  {X : Type w} [AddCommGroup X] [Module k[G] X]
  {π : FreeGroup (Fin n) →* G}


theorem augmentation_matrix (k : Type v) [CommRing k] (G : Type u) [Group G]
    [Group.IsFinitelyPresented G] :
    Band.FiniteMatrix k[G] (ideal k (⊤ : Subgroup G)) := by
  obtain ⟨n,π,hs,T,hT,hker⟩ := (inferInstance : Group.IsFinitelyPresented G)
  let a (g : FreeGroup (Fin n)) := delta k (⊤ : Subgroup G) ⟨π g,Subgroup.mem_top _⟩
  let e := Pi.basisFun k[G] (Fin n)
  let q := e.constr ℕ (fun i => a (FreeGroup.of i))
  have hq (i) : q (e i) = a (FreeGroup.of i) := e.constr_basis _ _ _
  obtain ⟨d,hg,hd⟩ := word_derivative k π e
  have he (w) : q (d w) = a w := by
    obtain ⟨u,hu⟩ := graph_map (π := π) (k := k) (fun w => q (d w))
      (fun x y => by rw [hd,map_add,map_smul])
    have ha (x y) : a (x*y) = a x + unitVec k (π x) • a y := by
      unfold a
      rw [map_mul]
      exact delta_mul k ⊤ ⟨π x,Subgroup.mem_top _⟩ ⟨π y,Subgroup.mem_top _⟩
    obtain ⟨v,hv⟩ := graph_map (π := π) (k := k) a ha
    have eq : u = v := by
      apply FreeGroup.ext_hom
      intro i
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
        ((hu _).2.trans (hv _).2.symm)
      change transVec (u _) = transVec (v _)
      rw [(hu _).1,(hv _).1,hg,hq]
    exact (hu w).1.symm.trans (eq ▸ (hv w).1)
  have ho : Function.Surjective q := by
    intro x
    change x ∈ LinearMap.range q
    refine ideal_induction k (fun y => y ∈ LinearMap.range q) ?_ (zero_mem _) ?_ ?_ x
    · intro t
      obtain ⟨g,hg⟩ := hs t.val
      exact ⟨d g,(he g).trans (congrArg (delta k ⊤) (Subtype.ext hg))⟩
    · exact fun _ _ => add_mem
    exact fun r _ hx => (LinearMap.range q).smul_mem r hx
  let J := Submodule.span k[G] (d '' T)
  have hh : J ≤ q.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t,ht,rfl⟩
    have ht' : t ∈ π.ker := hker ▸ Subgroup.subset_normalClosure ht
    rw [SetLike.mem_coe,LinearMap.mem_ker,he]
    apply Subtype.ext
    change difference k (π t) = 0
    rw [MonoidHom.mem_ker.mp ht',difference,unitVec_one,sub_self]
  obtain ⟨l,hl⟩ := descend (k := k) hs hker (fun x => J.mkQ (d x))
    (fun x y => by rw [hd,map_add,map_smul]) (fun t ht =>
      (Submodule.Quotient.mk_eq_zero J).mpr (Submodule.subset_span ⟨t,ht,rfl⟩))
  have eq : l.comp q = J.mkQ := by
    apply e.ext
    intro i
    rw [LinearMap.comp_apply,hq,← hg i]
    exact hl _
  have hk : q.ker ≤ J := by
    intro x hx
    apply (Submodule.Quotient.mk_eq_zero J).mp
    change J.mkQ x = 0
    rw [← eq,LinearMap.comp_apply,LinearMap.mem_ker.mp hx,map_zero]
  exact ⟨n,q,ho,by rw [le_antisymm hk hh];exact Submodule.fg_span (hT.image _)⟩

end Parafree.Pro.Fox

end

/-!
## Finite generation of the relative relations and reduction to the character kernel
-/

noncomputable section

namespace Parafree.Pro.Fox

universe u v w

open Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {k : Type v} [CommRing k] {n : ℕ}
  {X : Type w} [AddCommGroup X] [Module k[G] X]
  {π : FreeGroup (Fin n) →* G}


theorem quotient_matrix {R : Type u} [Ring R]
    {U V W : Type v} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module R U] [Module R V] [Module R W] (h : Band.FiniteMatrix R V)
    {i : U →ₗ[R] V} {q : V →ₗ[R] W} (he : Function.Exact i q)
    (hs : Function.Surjective q) (hu : Module.Finite R U) : Band.FiniteMatrix R W := by
  obtain ⟨n,f,hf,hk⟩ := h
  obtain ⟨m,g,hg⟩ := Module.Finite.exists_fin' R U
  obtain ⟨a,ha⟩ := Module.projective_lifting_property f (i.comp g) hf
  have he' (x) : f (a x) = i (g x) := DFunLike.congr_fun ha x
  have eq : (q.comp f).ker = f.ker ⊔ LinearMap.range a := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · intro v hv
      obtain ⟨x,hx⟩ := (he _).mp hv
      obtain ⟨y,rfl⟩ := hg x
      exact Submodule.mem_sup.mpr ⟨v-a y,by rw [LinearMap.mem_ker,map_sub,he',hx,sub_self],
        a y,⟨y,rfl⟩,sub_add_cancel _ _⟩
    · intro v hv
      rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mem_ker.mp hv,map_zero]
    rintro _ ⟨v,rfl⟩
    exact (he _).mpr ⟨g v,(he' v).symm⟩
  refine ⟨n,q.comp f,hs.comp hf,?_⟩
  rw [eq]
  exact hk.sup (Module.Finite.iff_fg.mp (Module.Finite.range a))

theorem relative_matrix {G : Type} [Group G] (k : Type v) [CommRing k] [Group.IsFinitelyPresented G]
    (H : Subgroup G) (hf : H.FG) :
    Band.FiniteMatrix k[G] (Pro.Rel k H) :=
  quotient_matrix (augmentation_matrix k G) (Derivative.ideal_exact k H)
    (ontoRel_surj k H ⊤) (Derivative.ideal_finite k hf)

open Fractions

theorem finite_at_kernel {α G : Type} [Group G] [Group.FG G] [Nontrivial G]
    {e : G →* P α} {p : ℕ} {M : Model G p} (h : Compatible e M)
    {H : Subgroup G} (hf : H.FG) (hi : Function.Bijective (Derivative.toTop M H)) :
    ∃ C : Band.Setup M, Band.FiniteMatrix (GroupRing C.L.W.char.ker p)
      (Band.Local C.L (Pro.Rel (ZMod p) H)) := by
  have hc := local_coherence h.injective
  let _ := hc ⊤ (Group.fg_def.mp inferInstance)
  have : Group.IsFinitelyPresented G := Group.IsFinitelyPresented.equiv Subgroup.topEquiv
  obtain ⟨n,f,hf,hk⟩ := relative_matrix (ZMod p) H hf
  exact Band.compression h f hf hk (Derivative.relative_iso h hi f hf)

end Parafree.Pro.Fox

end
