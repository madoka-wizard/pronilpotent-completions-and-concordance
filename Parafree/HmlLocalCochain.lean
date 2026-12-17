module

public import Parafree.HmlLocalPrism

/-!
# Relative degree-two cochains

An explicit prism formula with values in an arbitrary abelian group.
The homotopy is only required to be continuous on the specified subset.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A]
  {S T B : Set X}

def d (b : X → X → A) (x y z : X) := b y z - b x z + b x y

def ClosedOn (c : X → X → X → A) (V : Set X) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, ∀ r ∈ V,
    c y z r - c x z r + c x y r - c x y z = 0

def Normalized (c : X → X → X → A) : Prop :=
  ∀ x y, c x x y = 0 ∧ c x y y = 0

def ZeroOn (c : X → X → X → A) (V : Set X) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, c x y z = 0

def PrimitiveOn (c : X → X → X → A) (b : X → X → A) (V : Set X) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, d b x y z = c x y z

def prism (c : X → X → X → A) (f g : X → X) (x y : X) :=
  c (f x) (g x) (g y) - c (f x) (f y) (g y)

omit [TopologicalSpace X] in
theorem prism_eq {c : X → X → X → A} {U : Set X} (h : ClosedOn c U)
    {f g : X → X} (hf : MapsTo f S U) (hg : MapsTo g S U) {x y z : X}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    d (prism c f g) x y z = c (g x) (g y) (g z) - c (f x) (f y) (f z) := by
  have he (a) (ha : a ∈ U) (b) (hb : b ∈ U) (l) (hl : l ∈ U) (r) (hr : r ∈ U) :
      c b l r = c a l r - c a b r + c a b l := by
    have hh := h a ha b hb l hl r hr
    calc
      _ = c b l r - c a l r + c a b r - c a b l + (c a l r - c a b r + c a b l) := by abel
      _ = _ := by rw [hh,zero_add]
  rw [he _ (hf hx) _ (hg hx) _ (hg hy) _ (hg hz),
    ← sub_eq_zero]
  have h₁ := h _ (hf hx) _ (hf hy) _ (hg hy) _ (hg hz)
  have h₂ := h _ (hf hx) _ (hf hy) _ (hf hz) _ (hg hz)
  unfold d prism
  calc
    _ = (c (f y) (g y) (g z) - c (f x) (g y) (g z) + c (f x) (f y) (g z) -
          c (f x) (f y) (g y)) -
        (c (f y) (f z) (g z) - c (f x) (f z) (g z) + c (f x) (f y) (g z) -
          c (f x) (f y) (f z)) := by abel
    _ = 0 := by rw [h₁,h₂,sub_self]

/-- A compact part of the space deforms into B, inside T, relative to B. -/
structure Slide (S T B : Set X) where
  H : I → X → X
  compact : IsCompact S
  continuous : ContinuousOn (Function.uncurry H) (univ ×ˢ S)
  stay (t : I) : MapsTo (H t) S T
  start : MapsTo (H 0) S (B ∩ T)
  finish : EqOn (H 1) id S
  fixed (t : I) : EqOn (H t) id (B ∩ S)

theorem Slide.primitive (r : Slide S T B) {c : X → X → X → A}
    (hn : Normalized c) (hc : Near T (ClosedOn c)) (hz : Near (B ∩ T) (ZeroOn c)) :
    ∃ b : X → X → A, (∀ x, b x x = 0) ∧
      (∀ x ∈ B ∩ S, ∀ y ∈ B ∩ S, b x y = 0) ∧ Near S (PrimitiveOn c b) := by
  let P (t : I) := ∃ b : X → X → A, (∀ x, b x x = 0) ∧
    (∀ x ∈ B ∩ S, ∀ y ∈ B ∩ S, b x y = 0) ∧
      Near S (PrimitiveOn (fun x y z => c (r.H t x) (r.H t y) (r.H t z)) b)
  have h₀ : P 0 := by
    refine ⟨0,fun _ => rfl,fun _ _ _ _ => rfl,?_⟩
    intro x hx
    obtain ⟨V,hV,he⟩ := hz _ (r.start hx)
    have h : ContinuousOn (r.H 0) S :=
      r.continuous.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hu => ⟨mem_univ _,hu⟩)
    refine ⟨r.H 0 ⁻¹' V,(h x hx).tendsto_nhdsWithin r.start hV,?_⟩
    intro a ha b hb l hl
    simpa [d] using (he _ ha _ hb _ hl).symm
  have hstep (t u : I) (h : Near S (fun V => ∃ Z, ClosedOn c Z ∧
      MapsTo (r.H t) V Z ∧ MapsTo (r.H u) V Z)) (ht : P t) : P u := by
    obtain ⟨b,hb,hfix,hb'⟩ := ht
    refine ⟨b + prism c (r.H t) (r.H u),?_,?_,?_⟩
    · intro x
      simp only [Pi.add_apply,hb,zero_add,prism,(hn _ _).1,(hn _ _).2,sub_self]
    · intro x hx y hy
      simp only [Pi.add_apply,hfix x hx y hy,prism,r.fixed t hx,r.fixed u hx,
        r.fixed t hy,r.fixed u hy,(hn _ _).1,(hn _ _).2,sub_self,add_zero]
    intro x hx
    obtain ⟨V,hV,Z,hZ,ht,hu⟩ := h x hx
    obtain ⟨W,hW,hw⟩ := hb' x hx
    refine ⟨V ∩ W,inter_mem hV hW,?_⟩
    intro a ha l hl k hk
    have he := prism_eq hZ ht hu ha.1 hl.1 hk.1
    calc
      _ = d b a l k + d (prism c (r.H t) (r.H u)) a l k := by
        simp only [d,Pi.add_apply]; abel
      _ = _ := by rw [hw _ ha.2 _ hl.2 _ hk.2,he]; abel
  obtain ⟨b,hb,hf,h⟩ := propagate r.compact r.continuous r.stay hc P h₀ hstep
  refine ⟨b,hb,hf,fun x hx => ?_⟩
  obtain ⟨V,hV,hv⟩ := h x hx
  refine ⟨V ∩ S,inter_mem hV self_mem_nhdsWithin,?_⟩
  intro a ha l hl k hk
  simpa only [r.finish ha.2,r.finish hl.2,r.finish hk.2,id_eq] using hv _ ha.1 _ hl.1 _ hk.1

end Parafree.Pro.Homology.Transport

end
