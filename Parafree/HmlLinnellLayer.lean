module

public import Parafree.HmlCyclicRefinement
public import Parafree.WeightAxis
public import Parafree.PrimeCoefficients
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Restricting a central layer to an arbitrary subgroup
-/

noncomputable section

namespace Parafree.Fractions.Linnell

universe u

open scoped Classical
open HahnSeries

attribute [local instance] Skew.division

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {H J N K S : Subgroup G} {x y : M.D}


/-- For coefficients supported on S one only needs stability under S.
The degree need not be onto after restriction. -/
abbrev Part (M : Model G p) (S J : Subgroup G) :=
  Coeff (M.act.comp S.subtype) (J.subgroupOf S)

theorem subfield (M : Model G p) (S J : Subgroup G) :
    hull (M.act.comp S.subtype) (J.subgroupOf S) = hull M.act (J ⊓ S) := by
  rw [hull_comp,Subgroup.subgroupOf_map_subtype]

def layer (A : CyclicStep H J) (S : Subgroup G) :
    Layer (H.subgroupOf S) (J.subgroupOf S) ℤ where
  le := fun _ h => A.le h
  deg x := A.deg x.val
  prod _ ha _ hb := A.prod _ ha _ hb
  ker _ ha := A.ker _ ha

def base (M : Model G p) (hp : p.Prime) (S J : Subgroup G) [J.Normal] : Part M S J where
  ring := (M.on (J ⊓ S)).range
  group := fun {g} hg => M.act_on _ (show g.val ∈ J ⊓ S from ⟨hg,g.property⟩)
  stable := by
    intro g x hx
    apply (M.on_iff hp (J ⊓ S)).mpr
    apply (((M.on_iff hp (J ⊓ S)).mp hx).conjugate g.val).mono
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨Subgroup.Normal.conj_mem inferInstance _ ht.1 _,
      S.mul_mem (S.mul_mem g.property ht.2) (S.inv_mem g.property)⟩
  le := by
    rw [subfield]
    rintro _ ⟨z,rfl⟩
    exact M.on_mem_hull _ hp z

/-- Only powers represented by elements of S can have a nonzero coefficient.
The ambient Hahn expansion is left unchanged. -/
def Supported (A : CyclicStep H J) (hi : Independent M.act H)
    (B : Part M S H) (x : M.D) : Prop :=
  x ∈ hull M.act (J ⊓ S) ∧ ((layer A S).grade B).Good ((A.axis hi).exp x)

variable {A : CyclicStep H J} {hi : Independent M.act H}
  {B C : Part M S H}

theorem Supported.dom (h : Supported A hi B x) : x ∈ hull M.act J :=
  hull_mono inf_le_left h.1

theorem Supported.term (A : CyclicStep H J) (hi : Independent M.act H)
    (B : Part M S H) {g : G} (hg : g ∈ J ⊓ S) : Supported A hi B (M.act g) := by
  refine ⟨in_hull hg,?_⟩
  rw [A.exp_act hi hg.1]
  apply Skew.Grade.single
  refine Or.inr ⟨⟨g,hg.2⟩,hg.1,rfl,?_⟩
  change M.act g * M.act g⁻¹ ∈ B.ring
  rw [← map_mul,mul_inv_cancel,_root_.map_one]
  exact B.ring.one_mem

theorem Supported.enlarge (h : Supported A hi B x) (le : B.ring ≤ C.ring) :
    Supported A hi C x := by
  refine ⟨h.1,fun n => ?_⟩
  rcases (show (layer A S).Hom B n _ from h.2 n) with hz | ⟨g,hg,he,hb⟩
  · exact Or.inl hz
  exact Or.inr ⟨g,hg,he,le hb⟩

end Parafree.Fractions.Linnell

end

/-!
## Allowed supports form coefficient rings
-/

noncomputable section

namespace Parafree.Fractions.Linnell

universe u

open scoped Classical
open HahnSeries

attribute [local instance] Skew.division

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {H J N K S : Subgroup G} {x y : M.D}


variable {A : CyclicStep H J} {hi : Independent M.act H}
  {B C : Part M S H}

theorem Supported.stable (h : Supported A hi B x) (g : S) :
    Supported A hi B (conj M.act g.val x) := by
  let _ := A.upper
  constructor
  · have hh : x ∈ hull (M.act.comp S.subtype) (J.subgroupOf S) := by
      rw [subfield];exact h.1
    rw [← subfield]
    exact conj_mem g hh
  rw [A.conjugate hi _ h.dom]
  intro n
  change (layer A S).Hom B n (conj M.act g.val (((A.axis hi).exp x).coeff n))
  rcases (show (layer A S).Hom B n _ from h.2 n) with hz | ⟨t,ht,he,hb⟩
  · exact Or.inl (by rw [hz,_root_.map_zero])
  refine Or.inr ⟨g*t*g⁻¹,Subgroup.Normal.conj_mem inferInstance t ht g,
    (A.fixed g.val t.val ht).trans he,?_⟩
  have hh := B.stable g hb
  rw [_root_.map_mul,conj_act,show g*t⁻¹*g⁻¹ = (g*t*g⁻¹)⁻¹ by
    rw [mul_inv_rev,inv_inv,mul_inv_rev,mul_assoc]] at hh
  exact hh

def next (A : CyclicStep H J) (hi : Independent M.act H) (B : Part M S H) :
    Part M S J where
  ring :=
    { carrier := {x | Supported A hi B x}
      one_mem' := by
        change Supported A hi B 1
        simpa only [_root_.map_one] using Supported.term A hi B (J ⊓ S).one_mem
      zero_mem' := by
        refine ⟨zero_mem _,?_⟩
        rw [Axis.zero]
        exact Skew.Grade.zero _
      add_mem' := by
        intro x y h k
        change Supported A hi B x at h
        change Supported A hi B y at k
        refine ⟨add_mem h.1 k.1,?_⟩
        rw [(A.axis hi).add (CyclicStep.top h.dom) (CyclicStep.top k.dom)]
        exact Skew.Grade.Good.add h.2 k.2
      neg_mem' := by
        intro x h
        change Supported A hi B x at h
        refine ⟨neg_mem h.1,?_⟩
        rw [(A.axis hi).neg (CyclicStep.top h.dom)]
        exact Skew.Grade.Good.neg h.2
      mul_mem' := by
        intro x y h k
        change Supported A hi B x at h
        change Supported A hi B y at k
        refine ⟨mul_mem h.1 k.1,?_⟩
        rw [(A.axis hi).mul (CyclicStep.top h.dom) (CyclicStep.top k.dom)]
        exact Skew.Grade.Good.mul h.2 k.2 }
  group := fun {g} hg => Supported.term A hi B (show g.val ∈ J ⊓ S from ⟨hg,g.property⟩)
  stable := fun g _ hx => Supported.stable hx g
  le := by
    rw [subfield]
    exact fun _ h => h.1

end Parafree.Fractions.Linnell

end

/-!
## The leading coefficient in a subgroup and the rule for inverses
-/

noncomputable section

namespace Parafree.Fractions.Linnell

universe u

open scoped Classical
open HahnSeries

attribute [local instance] Skew.division

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {H J N K S : Subgroup G} {x y : M.D}


variable {A : CyclicStep H J} {hi : Independent M.act H}
  {B C : Part M S H}

theorem norm_coeff (A : CyclicStep H J) (hi : Independent M.act H)
    (hx : x ∈ hull M.act J) {g : G} (hg : g ∈ J) :
    A.take hi (x * M.act g⁻¹) = ((A.axis hi).exp x).coeff (A.deg g) * M.act g⁻¹ :=
  (A.axis hi).norm_coeff (CyclicStep.top hx)
    (g := ⟨g,hg⟩) (Subgroup.mem_top _)

theorem Supported.leading (h : Supported A hi B x) (hn : x ≠ 0) :
    ∃ g ∈ J ⊓ S, A.deg g = ((A.axis hi).exp x).order ∧
      A.take hi (x * M.act g⁻¹) ∈ B.ring ∧ A.take hi (x * M.act g⁻¹) ≠ 0 := by
  let z := (A.axis hi).exp x
  have hh : z.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (mt ((A.axis hi).zero_iff (CyclicStep.top h.dom)).mp hn)
  rw [leadingCoeff_eq] at hh
  have hl : (layer A S).Hom B z.order (z.coeff z.order) := h.2 _
  obtain ⟨g,hg,he,hb⟩ := hl.resolve_left hh
  change A.deg g.val = z.order at he
  refine ⟨g.val,⟨hg,g.property⟩,he,?_⟩
  rw [norm_coeff A hi h.dom (show g.val ∈ J from hg),he]
  exact ⟨hb,mul_ne_zero hh (act_ne_zero M.act _)⟩

theorem Supported.inverse (h : Supported A hi B x) (hn : x ≠ 0)
    {g : G} (hg : g ∈ J ⊓ S) (he : A.deg g = ((A.axis hi).exp x).order)
    (hu : (A.take hi (x * M.act g⁻¹))⁻¹ ∈ B.ring) :
    Supported A hi B x⁻¹ := by
  refine ⟨inv_mem h.1,?_⟩
  rw [(A.axis hi).inverse (CyclicStep.top h.dom)]
  apply Skew.Grade.Good.inverse h.2 (mt ((A.axis hi).zero_iff (CyclicStep.top h.dom)).mp hn)
  rw [leadingCoeff_eq,← he]
  rw [norm_coeff A hi h.dom hg.1] at hu
  exact Layer.Hom.inv (L := layer A S) (A := B) (g := ⟨g,hg.2⟩) hg.1 hu

/-- Only group elements outside S survive from a coset outside S. -/
theorem Supported.outside (h : Supported A hi B x) {g : G} (hg : g ∈ J) (ho : g ∉ S) :
    A.take hi (x*M.act g) = 0 ∨
    ∃ t ∈ H, t ∉ S ∧ ∃ c ∈ B.ring, A.take hi (x*M.act g) = c * M.act t := by
  have he := norm_coeff A hi h.dom (J.inv_mem hg)
  rw [inv_inv] at he
  rw [he]
  rcases (show (layer A S).Hom B (A.deg g⁻¹) _ from h.2 _) with hz | ⟨r,hr,hd,hb⟩
  · exact Or.inl (by rw [hz,zero_mul])
  have ht := (A.toLayer.eq (show r.val ∈ J from hr) (J.inv_mem hg)).mp hd
  rw [inv_inv] at ht
  refine Or.inr ⟨r.val*g,ht,fun h => ho ((S.mul_mem_cancel_left r.property).mp h),_,hb,?_⟩
  change _ = _ * M.act r.val⁻¹ * M.act (r.val*g)
  rw [mul_assoc,← map_mul,inv_mul_cancel_left]

end Parafree.Fractions.Linnell

end
