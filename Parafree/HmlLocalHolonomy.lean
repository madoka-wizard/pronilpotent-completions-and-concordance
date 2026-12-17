module

public import Parafree.HmlLocalTransport
import Mathlib.Tactic.Linarith

/-!
# Local transport and the usual fundamental group of a topological space

Mathlib multiplies based paths in the opposite order to path traversal.
The inverse of forward transport therefore defines a homomorphism.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X Y G K : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [Group G] [Group K] {S : Set X} {f u : X → X → G} {g l : G}

def first (t : I) : I :=
  ⟨t.val / 2,by constructor <;> linarith [t.property.1,t.property.2]⟩

def last (t : I) : I :=
  ⟨(t.val + 1) / 2,by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem first_cont : Continuous first :=
  (continuous_subtype_val.div_const (2 : ℝ)).subtype_mk _

theorem last_cont : Continuous last :=
  ((continuous_subtype_val.add continuous_const).div_const (2 : ℝ)).subtype_mk _

variable {x y z : X}

theorem first_eq (p : Path x y) (q : Path y z) : (p.trans q) ∘ first = p := by
  funext t
  change (p.trans q) (first t) = p t
  rw [← Path.extend_apply _ (first t).property,Path.extend_trans_of_le_half _ _
    (by change t.val / 2 ≤ 1/2; linarith [t.property.2]),
    show 2 * (first t).val = t.val by change 2 * (t.val / 2) = _; ring,
    Path.extend_apply _ t.property]

theorem last_eq (p : Path x y) (q : Path y z) : (p.trans q) ∘ last = q := by
  funext t
  change (p.trans q) (last t) = q t
  rw [← Path.extend_apply _ (last t).property,Path.extend_trans_of_half_le _ _
    (by change 1/2 ≤ (t.val + 1) / 2; linarith [t.property.1]),
    show 2 * (last t).val - 1 = t.val by change 2 * ((t.val + 1) / 2) - 1 = _; ring,
    Path.extend_apply _ t.property]

theorem Travels.trans {p : Path x y} {q : Path y z} (h : Travels f p g)
    (k : Travels f q l) (hf : Flat univ f) : Travels f (p.trans q) (g*l) := by
  obtain ⟨w,b,hb,rfl⟩ := hf.travels (p.trans q).continuous (fun _ => mem_univ _)
  have hp := hb.comp first_cont
  have hq := hb.comp last_cont
  rw [first_eq] at hp
  rw [last_eq] at hq
  have e : g = (b (first 0))⁻¹ * b (first 1) := h.unique ⟨_,hp,rfl⟩
  have e' : l = (b (last 0))⁻¹ * b (last 1) := k.unique ⟨_,hq,rfl⟩
  refine ⟨b,hb,?_⟩
  have h₀ : first 0 = 0 := by ext; change (0 : ℝ) / 2 = 0; ring
  have h₁ : last 1 = 1 := by ext; change ((1 : ℝ)+1) / 2 = 1; ring
  have hm : last 0 = first 1 := by ext; change ((0 : ℝ)+1) / 2 = 1/2; ring
  rw [e,e',h₀,h₁,hm,mul_assoc,mul_inv_cancel_left]

theorem Travels.homotopy {p q : Path x y} (h : Travels f p g)
    (hf : Flat univ f) (he : p.Homotopic q) : Travels f q g := by
  obtain ⟨H⟩ := he
  exact h.square hf (fun t s => H (t,s)) H.continuous (fun _ _ => mem_univ _)
    H.apply_zero H.apply_one (fun t => (H.source t).trans (H.source 0).symm)
    (fun t => (H.target t).trans (H.target 0).symm)

omit [TopologicalSpace X] in
theorem Travels.map {p : I → X} (h : Travels f p g) (π : G →* K) :
    Travels (fun x y => π (f x y)) p (π g) := by
  obtain ⟨b,hb,rfl⟩ := h
  refine ⟨π ∘ b,?_,by simp only [Function.comp_apply,map_mul,map_inv]⟩
  intro t
  obtain ⟨O,hO,he⟩ := hb t
  exact ⟨O,hO,fun _ hx _ hy => (map_mul _ _ _).symm.trans (congrArg π (he _ hx _ hy))⟩

theorem Travels.congr {p : I → X} (h : Travels f p g) (hp : Continuous p)
    (hs : ∀ t, p t ∈ S) (he : Agree S u f) : Travels u p g := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨a,?_,rfl⟩
  intro t
  obtain ⟨O,hO,ho⟩ := ha t
  obtain ⟨V,hV,hv⟩ := he _ (hs t)
  have hm : MapsTo p univ S := fun x _ => hs x
  have hn : p ⁻¹' V ∈ 𝓝 t := by
    rw [← nhdsWithin_univ]
    exact (hp.continuousWithinAt.tendsto_nhdsWithin hm) hV
  refine ⟨O ∩ p ⁻¹' V,inter_mem hO hn,?_⟩
  intro a ha b hb
  rw [hv _ ha.2 _ hb.2,ho _ ha.1 _ hb.1]

abbrev cls (p : Path x x) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)

theorem cls_surj (a : FundamentalGroup X x) : ∃ p : Path x x, cls p = a :=
  Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)

theorem Flat.holonomy (hf : Flat univ f) (x : X) :
    ∃ φ : FundamentalGroup X x →* G, ∀ p : Path x x, Travels f p (φ (cls p))⁻¹ := by
  choose path hpath using fun a : FundamentalGroup X x => cls_surj a
  choose t ht using fun a => hf.travels (path a).continuous (fun _ => mem_univ _)
  have he (p : Path x x) : Travels f p (t (cls p)) :=
    (ht _).homotopy hf (Path.Homotopic.Quotient.eq.mp (hpath (cls p)))
  have hm (a b : FundamentalGroup X x) : (t (a*b))⁻¹ = (t a)⁻¹ * (t b)⁻¹ := by
    have hh := he ((path b).trans (path a))
    have hab : cls ((path b).trans (path a)) = a*b :=
      (show cls (path a) * cls (path b) = a*b by rw [hpath,hpath])
    rw [hab] at hh
    rw [hh.unique ((ht b).trans (ht a) hf),mul_inv_rev]
  refine ⟨MonoidHom.mk' (fun a => (t a)⁻¹) hm,fun p => ?_⟩
  change Travels f p ((t (cls p))⁻¹)⁻¹
  rw [inv_inv]
  exact he p

end Parafree.Pro.Homology.Transport

end
