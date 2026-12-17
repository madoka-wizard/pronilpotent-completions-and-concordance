module

public import Parafree.HmlBarMap
public import Parafree.HmlBarSplit
public import Parafree.HmlChange
public import Mathlib.Tactic.Abel

/-!
# A relative primitive for an integral 2-connected map

A 2-cocycle on G, with values in any trivial abelian coefficient group, has
a prescribed primitive along j : F → G. Extend it over G by descent along
C₂(G) ⊕ C₁(F) → C₁(G). No freeness assumption on either abelianization.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Revised.Stallings

open CategoryTheory groupHomology Finsupp Orr

variable {F G A : Type} [Group F] [Group G] [AddCommGroup A]

namespace Relative

abbrev C₁ (G : Type) := G →₀ ℤ
abbrev C₂ (G : Type) := G × G →₀ ℤ

abbrev d (G : Type) [Group G] : C₂ G →+ C₁ G :=
  (Coeff.bd G).toAddMonoidHom

theorem d_atom (x y : G) (n : ℤ) :
    d G (single (x,y) n) = single y n - single (x*y) n + single x n :=
  d₂₁_single (A := Orr.trivial G) (x,y) n

abbrev cls (G : Type) [Group G] : C₁ G →+ H1 (Orr.trivial G) :=
  (H1π (Orr.trivial G)).hom.toAddMonoidHom.comp
    (cycles₁IsoOfIsTrivial (Orr.trivial G)).inv.hom.toAddMonoidHom

theorem cls_zero (w : C₁ G) : cls G w = 0 ↔ ∃ v, d G v = w :=
  H1π_eq_zero_iff ((cycles₁IsoOfIsTrivial (Orr.trivial G)).inv w)

theorem cls_d (x : C₂ G) : cls G (d G x) = 0 := (cls_zero _).mpr ⟨x,rfl⟩

variable (j : F →* G)

abbrev p₁ : C₁ F →+ C₁ G :=
  (chainsMap₁ (B := Orr.trivial G) j (𝟙 (Orr.trivial F))).hom.toAddMonoidHom

abbrev p₂ : C₂ F →+ C₂ G :=
  (chainsMap₂ (B := Orr.trivial G) j (𝟙 (Orr.trivial F))).hom.toAddMonoidHom

theorem p₁_single (x : F) (n : ℤ) :
    p₁ j (single x n) = single (j x) n := by
  change chainsMap₁ (B := Orr.trivial G) j (𝟙 (Orr.trivial F)) (single x n) = _
  simp [chainsMap₁]
  rfl

theorem p₂_single (x y : F) (n : ℤ) :
    p₂ j (single (x,y) n) = single (j x,j y) n := by
  change chainsMap₂ (B := Orr.trivial G) j (𝟙 (Orr.trivial F)) (single (x,y) n) = _
  simp [chainsMap₂]
  rfl

theorem natural_d (u : C₂ F) : d G (p₂ j u) = p₁ j (d F u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | single a n =>
    obtain ⟨x,y⟩ := a
    rw [p₂_single,d_atom,d_atom,map_add,map_sub,p₁_single,p₁_single,p₁_single,map_mul]

theorem natural_cls (w : C₁ F) :
    inducedH j 1 (cls F w) = cls G (p₁ j w) := by
  change inducedH j 1 (H1π _ _) = H1π _ _
  erw [inducedH,H1π_comp_map_apply]
  apply congrArg (H1π (Orr.trivial G))
  apply Subtype.ext
  rfl

abbrev integral₁ (b : F → A) : C₁ F →+ A :=
  (linearCombination ℤ b).toAddMonoidHom

abbrev integral₂ (c : G → G → A) : C₂ G →+ A :=
  (Surface.integrate ℤ c).toAddMonoidHom

omit [Group F] in
theorem eval₁ (b : F → A) (x : F) (n : ℤ) :
    integral₁ b (single x n) = n • b x :=
  linearCombination_single _ _ _

omit [Group G] in
theorem eval₂ (c : G → G → A) (x y : G) (n : ℤ) :
    integral₂ c (single (x,y) n) = n • c x y :=
  linearCombination_single _ _ _

variable {j} {c : G → G → A} {b : F → A}

theorem pull_eval (hb : ∀ x y, c (j x) (j y) = b y - b (x*y) + b x)
    (v : C₂ F) : integral₂ c (p₂ j v) = integral₁ b (d F v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a w ha hw => simp only [map_add,ha,hw]
  | single a n =>
    obtain ⟨x,y⟩ := a
    rw [p₂_single,eval₂,d_atom,map_add,map_sub,eval₁,eval₁,eval₁,hb,smul_add,smul_sub]

theorem kills_cycles (h₂ : Epi (inducedH j 2)) (hc : Surface.Closed c)
    (hb : ∀ x y, c (j x) (j y) = b y - b (x*y) + b x)
    (x : C₂ G) (hx : d G x = 0) : integral₂ c x = 0 := by
  let z : cycles₂ (Orr.trivial G) := ⟨x,hx⟩
  obtain ⟨u,hu⟩ := (ModuleCat.epi_iff_surjective _).mp h₂ (H2π _ z)
  obtain ⟨v,hv⟩ := Coeff.pi₂_surj (Orr.trivial F) u
  let w := mapCycles₂ (B := Orr.trivial G) j (𝟙 (Orr.trivial F)) v
  have he : H2π _ w = H2π _ z := by
    rw [← hu,← hv]
    exact (H2π_comp_map_apply (B := Orr.trivial G) j (𝟙 (Orr.trivial F)) v).symm
  have hz : H2π _ (z - w) = 0 := by rw [map_sub,he,sub_self]
  have ht : integral₂ c (x - p₂ j v.val) = 0 :=
    Surface.kills_boundary ℤ hc ((H2π_eq_zero_iff (z - w)).mp hz)
  have hd : d F v.val = 0 := v.property
  rwa [map_sub,pull_eval hb,hd,map_zero,sub_zero] at ht

def total (j : F →* G) : C₂ G × C₁ F →+ C₁ G :=
  AddMonoidHom.mk' (fun u => d G u.1 + p₁ j u.2) (by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    abel)

theorem total_surj (h₁ : IsIso (inducedH j 1)) : Function.Surjective (total j) := by
  intro x
  obtain ⟨y,hy⟩ := (ModuleCat.epi_iff_surjective (inducedH j 1)).mp inferInstance (cls G x)
  obtain ⟨a,rfl⟩ := letter_surj F y
  let w : C₁ F := single a 1
  have he : cls G (x - p₁ j w) = 0 := by
    rw [map_sub,← natural_cls,sub_eq_zero]
    exact hy.symm
  obtain ⟨v,hv⟩ := (cls_zero _).mp he
  exact ⟨(v,w),show d G v + p₁ j w = x by rw [hv,sub_add_cancel]⟩

def evaluate (c : G → G → A) (b : F → A) : C₂ G × C₁ F →+ A :=
  AddMonoidHom.mk' (fun u => integral₂ c u.1 + integral₁ b u.2) (by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    abel)

theorem total_kernel (h₁ : IsIso (inducedH j 1)) (h₂ : Epi (inducedH j 2))
    (hc : Surface.Closed c) (hb : ∀ x y, c (j x) (j y) = b y - b (x*y) + b x)
    (u : C₂ G × C₁ F) (hu : total j u = 0) : evaluate c b u = 0 := by
  obtain ⟨x,w⟩ := u
  change d G x + p₁ j w = 0 at hu
  have hw : cls F w = 0 := by
    apply (ModuleCat.mono_iff_injective (inducedH j 1)).mp inferInstance
    rw [natural_cls,map_zero]
    have hh := congrArg (cls G) hu
    rwa [map_add,cls_d,zero_add,map_zero] at hh
  obtain ⟨v,rfl⟩ := (cls_zero _).mp hw
  rw [← natural_d,← map_add] at hu
  have hz := kills_cycles h₂ hc hb _ hu
  rw [map_add,pull_eval hb] at hz
  exact hz

theorem primitive (h₁ : IsIso (inducedH j 1)) (h₂ : Epi (inducedH j 2))
    (hc : Surface.Closed c) (hb : ∀ x y, c (j x) (j y) = b y - b (x*y) + b x) :
    ∃ a : G → A, (∀ x y, c x y = a y - a (x*y) + a x) ∧ ∀ x, a (j x) = b x := by
  let s := total_surj h₁
  let k := total_kernel h₁ h₂ hc hb
  let t := Coeff.descend (total j) s (evaluate c b) k
  have ht (x : C₂ G) (w : C₁ F) :
      t (d G x + p₁ j w) = integral₂ c x + integral₁ b w :=
    Coeff.descend_apply (total j) s (evaluate c b) k (x,w)
  refine ⟨fun x => t (single x 1),?_,?_⟩
  · intro x y
    have he := ht (single (x,y) 1) 0
    rw [map_zero,add_zero,map_zero,add_zero,d_atom,map_add,map_sub,eval₂,one_smul] at he
    exact he.symm
  · intro x
    have he := ht 0 (single x 1)
    rwa [map_zero,zero_add,map_zero,zero_add,p₁_single,eval₁,one_smul] at he

end Relative
end Parafree.Pro.Homology.Revised.Stallings

end

