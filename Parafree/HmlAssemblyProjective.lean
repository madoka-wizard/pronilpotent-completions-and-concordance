module

public import Parafree.HmlStepQuotient
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Extending a partial splitting when a quotient is projective
-/

noncomputable section

namespace Parafree.Pro.Filtration

variable {R : Type} [Ring R] {V Y : Type}
  [AddCommGroup V] [Module R V] [AddCommGroup Y] [Module R Y]
  {p : Y →ₗ[R] V} {P Q W : Submodule R V} {U : Submodule R Y}

def Adds (P Q : Submodule R V) : Prop :=
  ∃ (J : Type) (_ : AddCommGroup J) (_ : Module R J) (_ : Module.Projective R J)
    (q : Q →ₗ[R] J), Function.Surjective q ∧ ∀ x : Q, q x = 0 ↔ x.val ∈ P

structure Split (p : Y →ₗ[R] V) (P : Submodule R V) (U : Submodule R Y) : Prop where
  image : U.map p = P
  zero : ∀ x ∈ U, p x = 0 → x = 0

theorem Split.preimage (h : Split p P U) {x : V} (hx : x ∈ P) : ∃ y ∈ U, p y = x :=
  Submodule.mem_map.mp (h.image.symm ▸ hx)

theorem Split.mem (h : Split p P U) {x : Y} (hx : x ∈ U) : p x ∈ P := by
  rw [← h.image]
  exact ⟨_,hx,rfl⟩

theorem Split.extend (h : Split p P U) (i : P ≤ Q) (j : Q ≤ W)
    (f : Y →ₗ[R] W) (hf : Function.Surjective f) (he : ∀ y, (f y).val = p y)
    (ha : Adds P Q) : ∃ U' : Submodule R Y, U ≤ U' ∧ Split p Q U' := by
  obtain ⟨J,gJ,mJ,pJ,q,hq,hk⟩ := ha
  obtain ⟨s,hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  obtain ⟨l,hl⟩ := Module.projective_lifting_property f ((Submodule.inclusion j).comp s) hf
  have hh (t : J) : p (l t) = (s t).val :=
    (he _).symm.trans (congrArg Subtype.val (DFunLike.congr_fun hl t))
  have hs' (t : J) : q (s t) = t := DFunLike.congr_fun hs t
  refine ⟨U ⊔ l.range,le_sup_left,⟨le_antisymm ?_ ?_,?_⟩⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x,hx,_,⟨t,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add,hh]
    exact Q.add_mem (i (h.mem hx)) (s t).property
  · intro y hy
    let v : Q := ⟨y,hy⟩
    have hz : v.val - (s (q v)).val ∈ P :=
      (hk (v-s (q v))).mp (by rw [map_sub,hs',sub_self])
    obtain ⟨x,hx,he'⟩ := h.preimage hz
    refine ⟨x+l (q v),Submodule.add_mem_sup hx ⟨_,rfl⟩,?_⟩
    rw [map_add,he',hh,sub_add_cancel]
  intro y hy h0
  obtain ⟨x,hx,_,⟨t,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add,hh] at h0
  have hv : (s t).val ∈ P := by
    rw [eq_neg_of_add_eq_zero_right h0]
    exact P.neg_mem (h.mem hx)
  have ht := (hs' t).symm.trans ((hk (s t)).mpr hv)
  subst t
  rw [map_zero,add_zero]
  rw [map_zero,Submodule.coe_zero,add_zero] at h0
  exact h.zero _ hx h0

end Parafree.Pro.Filtration

end

/-!
## Taking directed unions of compatible partial splittings
-/

noncomputable section

namespace Parafree.Pro.Filtration

variable {R : Type} [Ring R] {V Y : Type}
  [AddCommGroup V] [Module R V] [AddCommGroup Y] [Module R Y]
  {p : Y →ₗ[R] V} {P Q W : Submodule R V} {U : Submodule R Y}

variable {ι : Type} {F : Set ι → Submodule R V}

def Continuous (F : Set ι → Submodule R V) : Prop :=
  ∀ {I : Type} [Nonempty I] (T : I → Set ι), Directed (· ⊆ ·) T →
    ∀ x ∈ F (⋃ i, T i), ∃ i, x ∈ F (T i)

theorem split_union {I : Type} [Nonempty I] (T : I → Set ι) (D : I → Submodule R Y)
    (ht : Directed (· ⊆ ·) T) (hd : Directed (· ≤ ·) D)
    (hm : Monotone F) (hc : Continuous F)
    (hs : ∀ i, Split p (F (T i)) (D i)) :
    Split p (F (⋃ i, T i)) (⨆ i, D i) := by
  refine ⟨le_antisymm ?_ ?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨i,hi⟩ := (Submodule.mem_iSup_of_directed D hd).mp hy
    exact hm (Set.subset_iUnion T i) ((hs i).mem hi)
  · intro x hx
    obtain ⟨i,hi⟩ := hc T ht x hx
    obtain ⟨y,hy,rfl⟩ := (hs i).preimage hi
    exact ⟨y,Submodule.mem_iSup_of_mem i hy,rfl⟩
  intro x hx he
  obtain ⟨i,hi⟩ := (Submodule.mem_iSup_of_directed D hd).mp hx
  exact (hs i).zero x hi he

theorem maximal (p : Y →ₗ[R] V) (hm : Monotone F) (hc : Continuous F)
    (h0 : F ∅ = ⊥) :
    ∃ (T : Set ι) (D : Submodule R Y), Split p (F T) D ∧
      ∀ T' D', Split p (F T') D' → T ⊆ T' → D ≤ D' → T' ⊆ T := by
  let S : Set (Set ι × Submodule R Y) := {u | Split p (F u.1) u.2}
  have he : (∅,⊥) ∈ S := by
    change Split p (F ∅) ⊥
    rw [h0]
    exact ⟨Submodule.map_bot _,fun _ hx _ => (Submodule.mem_bot R).mp hx⟩
  have hb : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ A ∈ c, ∃ U ∈ S, ∀ B ∈ c, B ≤ U := by
    intro c hs hchain A hA
    let _ : Nonempty c := ⟨⟨A,hA⟩⟩
    let T (i : c) := i.val.1
    let D (i : c) := i.val.2
    have ht : Directed (· ⊆ ·) T := by
      intro i j
      rcases hchain.total i.property j.property with hij|hji
      · exact ⟨j,hij.1,le_rfl⟩
      exact ⟨i,le_rfl,hji.1⟩
    have hd : Directed (· ≤ ·) D := by
      intro i j
      rcases hchain.total i.property j.property with hij|hji
      · exact ⟨j,hij.2,le_rfl⟩
      exact ⟨i,le_rfl,hji.2⟩
    exact ⟨(⋃ i, T i,⨆ i, D i),split_union T D ht hd hm hc (fun i => hs i.property),
      fun B hB => ⟨Set.subset_iUnion T (⟨B,hB⟩ : c),le_iSup D (⟨B,hB⟩ : c)⟩⟩
  obtain ⟨⟨T,D⟩,_,hs,hmax⟩ := zorn_le_nonempty₀ S hb (∅,⊥) he
  exact ⟨T,D,hs,fun T' D' h i j => (hmax (y := (T',D')) h ⟨i,j⟩).1⟩

end Parafree.Pro.Filtration

end

/-!
## Projectivity of a continuous filtration by projective quotients
-/

noncomputable section

namespace Parafree.Pro.Filtration

variable {R : Type} [Ring R] {V Y : Type}
  [AddCommGroup V] [Module R V] [AddCommGroup Y] [Module R Y]
  {p : Y →ₗ[R] V} {P Q W : Submodule R V} {U : Submodule R Y}

theorem Split.final (f : Y →ₗ[R] P) (h : Split (P.subtype.comp f) P U) :
    ∃ s : P →ₗ[R] Y, f.comp s = LinearMap.id := by
  let g := f.comp U.subtype
  have hg : Function.Bijective g := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      exact Subtype.ext (h.zero x.val x.property
        (show (g x).val = (0 : V) by rw [hx];rfl))
    intro x
    obtain ⟨y,hy,he⟩ := h.preimage x.property
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  let d := LinearEquiv.ofBijective g hg
  exact ⟨U.subtype.comp d.symm.toLinearMap,LinearMap.ext (fun x => d.apply_symm_apply x)⟩

theorem projective {ι : Type} (F : Set ι → Submodule R V)
    (hm : Monotone F) (hc : Continuous F)
    (h0 : F ∅ = ⊥) (ha : ∀ T : Set ι, ∀ i ∉ T, Adds (F T) (F (insert i T))) :
    Module.Projective R (F Set.univ) := by
  classical
  apply Module.Projective.of_lifting_property''
  intro f hf
  let p := (F Set.univ).subtype.comp f
  obtain ⟨T,U,h,hmax⟩ := maximal p hm hc h0
  have ht : T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_contra hn
    obtain ⟨D,i,hs⟩ := h.extend (hm (Set.subset_insert x T)) (hm (Set.subset_univ _))
      f hf (fun _ => rfl) (ha T x hn)
    exact hn (hmax _ D hs (Set.subset_insert _ _) i (Set.mem_insert _ _))
  subst T
  exact Split.final f h

end Parafree.Pro.Filtration

end
