module

public import Parafree.HmlPathCharts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The universal transport of a compact locally simply connected space

A choice of basing paths converts the fundamental groupoid into labels
in a single fundamental group. The transport along every based loop is
the inverse of its usual class, with Mathlib's multiplication convention.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval Path.Homotopic.Quotient

def mix (t a b : I) : I :=
  ⟨(1-t.val)*a.val + t.val*b.val,by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) a.property.1)
        (mul_nonneg t.property.1 b.property.1)
    · have h₁ := mul_le_mul_of_nonneg_left a.property.2 (sub_nonneg.mpr t.property.2)
      have h₂ := mul_le_mul_of_nonneg_left b.property.2 t.property.1
      linarith⟩

theorem mix_start (a b : I) : mix 0 a b = a := by
  apply Subtype.ext
  change (1-(0:ℝ))*a.val + 0*b.val = _
  ring

theorem mix_end (a b : I) : mix 1 a b = b := by
  apply Subtype.ext
  change (1-(1:ℝ))*a.val + 1*b.val = _
  ring

theorem mix_diag (t a : I) : mix t a a = a := by
  apply Subtype.ext
  change (1-t.val)*a.val+t.val*a.val = _
  ring

theorem continuous_mix {D : Type} [TopologicalSpace D] {t a b : D → I}
    (ht : Continuous t) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z => mix (t z) (a z) (b z)) := by
  apply continuous_induced_rng.mpr
  have h := continuous_subtype_val.comp ht
  exact ((continuous_const.sub h).mul (continuous_subtype_val.comp ha)).add
    (h.mul (continuous_subtype_val.comp hb))

def line (a b : I) : Path a b where
  toFun t := mix t a b
  continuous_toFun := continuous_mix continuous_id continuous_const continuous_const
  source' := mix_start _ _
  target' := mix_end _ _

theorem interval_homotopic {a b : I} (p q : Path a b) : p.Homotopic q := by
  let F : C(I × I,I) := ⟨fun z => mix z.1 (p z.2) (q z.2),
    continuous_mix continuous_fst (p.continuous.comp continuous_snd) (q.continuous.comp continuous_snd)⟩
  refine ⟨⟨⟨F,fun _ => mix_start _ _,fun _ => mix_end _ _⟩,?_⟩⟩
  intro t s hs
  change mix t (p s) (q s) = p s
  rcases hs with rfl|rfl <;> simp [mix_diag]

variable {X : Type} [TopologicalSpace X]

def part (p : C(I,X)) (a b : I) : Path (p a) (p b) := (line a b).map p.continuous

theorem part_join (p : C(I,X)) (a b c : I) :
    ((part p a b).trans (part p b c)).Homotopic (part p a c) := by
  unfold part
  rw [← Path.map_trans]
  exact (interval_homotopic _ _).map p

theorem part_small (p : C(I,X)) (t : I) {U : Set X} (hu : U ∈ 𝓝 (p t)) :
    ∃ W ∈ 𝓝 t, ∀ x ∈ W, ∀ y ∈ W, ∀ r, part p x y r ∈ U := by
  let m : I × I × I → X := fun z => p (mix z.1 z.2.1 z.2.2)
  have hm : Continuous m := p.continuous.comp (continuous_mix continuous_fst
    (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))
  have hi : univ ×ˢ ({(t,t)} : Set (I × I)) ⊆ m ⁻¹' interior U := by
    rintro ⟨r,s⟩ ⟨_,hs⟩
    change s = (t,t) at hs
    subst s
    change p (mix r t t) ∈ interior U
    rw [mix_diag]
    exact mem_interior_iff_mem_nhds.mpr hu
  obtain ⟨O,V,_,hv,ho,hs,he⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (isOpen_interior.preimage hm) hi
  obtain ⟨W,hw,Z,hz,ht⟩ := mem_nhds_prod_iff.mp (hv.mem_nhds (hs (mem_singleton _)))
  refine ⟨W ∩ Z,inter_mem hw hz,?_⟩
  intro x hx y hy r
  exact interior_subset (he (show (r,x,y) ∈ O ×ˢ V from ⟨ho (mem_univ _),ht ⟨hx.1,hy.2⟩⟩))

namespace Short

variable (s : Short X) (o : X) {x y z : X}

def label (p : Path x y) : FundamentalGroup X o :=
  (FundamentalGroup.fromPath (((Path.Homotopic.Quotient.mk (s.edge o x)).trans (Path.Homotopic.Quotient.mk p)).trans (Path.Homotopic.Quotient.mk (s.edge o y)).symm))⁻¹

theorem label_of_homotopic {p q : Path x y} (h : p.Homotopic q) :
    s.label o p = s.label o q := by
  unfold label
  rw [Path.Homotopic.Quotient.eq.mpr h]

theorem label_refl (x : X) : s.label o (Path.refl x) = 1 := by
  unfold label
  rw [mk_refl,trans_refl,trans_symm]
  exact inv_one

theorem label_join (p : Path x y) (q : Path y z) :
    s.label o (p.trans q) = s.label o p * s.label o q := by
  unfold label
  rw [← mul_inv_rev,FundamentalGroup.mul_def,mk_trans]
  apply congrArg Inv.inv
  apply congrArg FundamentalGroup.fromPath
  simp only [trans_assoc]
  rw [← trans_assoc (Path.Homotopic.Quotient.mk (s.edge o y)).symm (Path.Homotopic.Quotient.mk (s.edge o y)),symm_trans,refl_trans]

theorem label_ext {r t : X} {p : Path x y} {q : Path r t} (he : ∀ a, p a = q a) :
    s.label o p = s.label o q := by
  have hx : x = r := p.source.symm.trans ((he 0).trans q.source)
  have hy : y = t := p.target.symm.trans ((he 1).trans q.target)
  subst r t
  rw [show p = q from Path.ext (funext he)]

theorem edge_refl (x : X) : (s.edge x x).Homotopic (Path.refl x) := by
  obtain ⟨V,hv,W,hs,he,hh⟩ := s.local_path x
  have hx := mem_of_mem_nhds hv
  exact hh _ _ _ _ (he x hx x hx) (fun _ => hs hx)

theorem label_loop (p : Path o o) : s.label o p = (cls p)⁻¹ := by
  unfold label
  rw [Path.Homotopic.Quotient.eq.mpr (s.edge_refl o),mk_refl,refl_trans]
  have h : (Path.Homotopic.Quotient.refl o).symm = Path.Homotopic.Quotient.refl o :=
    (refl_trans _).symm.trans (trans_symm _)
  rw [h,trans_refl]


def universal (a b : X) := s.label o (s.edge a b)

theorem flat : Flat univ (s.universal o) := by
  refine ⟨fun x => (s.label_of_homotopic o (s.edge_refl x)).trans (s.label_refl o x),?_⟩
  intro t _
  obtain ⟨V,hv,W,_,he,hh⟩ := s.local_path t
  refine ⟨V,mem_nhdsWithin_of_mem_nhds hv,?_⟩
  intro a ha b hb c hc
  unfold universal
  rw [← s.label_join]
  apply s.label_of_homotopic
  apply hh
  · intro r
    have hr := mem_range_self (f := (s.edge a b).trans (s.edge b c)) r
    rw [Path.trans_range] at hr
    rcases hr with ⟨u,hu⟩|⟨u,hu⟩
    · exact hu ▸ he a ha b hb u
    · exact hu ▸ he b hb c hc u
  exact he a ha c hc

theorem travels (p : Path o o) : Travels (s.universal o) p (cls p)⁻¹ := by
  let a (t : I) := s.label o (part p.toContinuousMap 0 t)
  refine ⟨a,?_,?_⟩
  · intro t
    obtain ⟨V,hv,W,hs,he,hh⟩ := s.local_path (p t)
    obtain ⟨O,hO,ho⟩ := part_small p.toContinuousMap t hv
    have hn := p.continuous.continuousAt (x := t) hv
    refine ⟨O ∩ p ⁻¹' V,inter_mem hO hn,?_⟩
    intro x hx y hy
    have h1 : (s.edge (p x) (p y)).Homotopic (part p.toContinuousMap x y) :=
      hh _ _ _ _ (he _ hx.2 _ hy.2) (fun u => hs (ho x hx.1 y hy.1 u))
    unfold a universal
    rw [s.label_of_homotopic o h1,← s.label_join]
    exact s.label_of_homotopic _ (part_join _ _ _ _)
  · have h₀ : a 0 = 1 := by
      refine Eq.trans (s.label_ext o (q := Path.refl o) ?_) (s.label_refl o _)
      intro t
      change p (mix t 0 0) = o
      rw [mix_diag,p.source]
    have h₁ : a 1 = (cls p)⁻¹ := by
      refine Eq.trans (s.label_ext o (q := p) ?_) (s.label_loop o _)
      intro t
      change p (mix t 0 1) = p t
      have ht : mix t 0 1 = t := by
        apply Subtype.ext
        change (1-t.val)*0+t.val*1 = t.val
        ring
      rw [ht]
    rw [h₀,h₁,inv_one,one_mul]

end Short

end Parafree.Pro.Homology.Transport

end
