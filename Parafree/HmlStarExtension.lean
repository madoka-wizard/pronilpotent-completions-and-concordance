module

public import Parafree.HmlStarPath
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The map from the prescribed set into the tree
-/

noncomputable section

namespace Parafree.Adic.Star

open Monoid.CoprodI MulAction
open scoped Classical

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]


variable {K V : Type} [Group K] [MulAction K V]
  (s : OrbitSection K V) {σ : K →* D K V}

abbrev loc (s : OrbitSection K V) (P : V → D K V) (v : V) := P v * take V (s.move v)

def image (P : V → D K V) (v : V) : Y K V :=
  mark (.inl (s.base v)) (loc s P v)

theorem proj_loc {P : V → D K V} (hp : ∀ v, proj (factors K V) (P v) = 1) (v : V) :
    proj (factors K V) (loc s P v) = s.move v := by
  rw [loc,map_mul,hp,proj_take,one_mul]

theorem image_inj {P : V → D K V} (hp : ∀ v, proj (factors K V) (P v) = 1) :
    Function.Injective (image s P) := by
  intro v w h
  have hb : s.base v = s.base w := Sum.inl.inj (mark_index h)
  unfold image at h
  rw [hb] at h
  obtain ⟨a,ha⟩ := mark_eq.mp h
  have hq := congrArg (proj (factors K V)) ha
  rw [map_mul,map_inv,proj_loc _ hp,proj_loc _ hp,proj_of] at hq
  have hs : (s.move w)⁻¹ * s.move v ∈ stabilizer K (s.base w) := hq.symm ▸ a.property
  rw [mem_stabilizer_iff,mul_smul,inv_smul_eq_iff,s.move_base,← hb,s.move_base] at hs
  exact hs

theorem image_equivariant {P : V → D K V}
    (h : ∀ (k : K) (v : V), P (k • v) * (liftAction s).val k v = σ k * P v)
    (k : K) (v : V) : act (σ k) (image s P v) = image s P (k • v) := by
  rw [image,image,act_mark,s.base_smul,mark_eq]
  refine ⟨⟨s.delta k v,s.delta_mem k v⟩,?_⟩
  have hh : loc s P (k • v) * delta s k v = σ k * loc s P v := by
    have hh := congrArg (fun x => x * take V (s.move v)) (h k v)
    simpa [liftAction,loc,mul_assoc] using hh
  rw [← hh,inv_mul_cancel_left,delta,lift_mem _ _ (s.delta_mem k v)]
  rfl

end Parafree.Adic.Star

end

/-!
## All added vertices have cyclic or trivial stabilizer
-/

noncomputable section

namespace Parafree.Adic.Star

open Monoid.CoprodI MulAction
open scoped Classical

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]


open Vertex

variable {K V : Type} [Group K] [MulAction K V] (σ : K →* D K V)
    (hs : ∀ a : K, proj (factors K V) (σ a) = a)

include hs in
theorem fixed_factor {i : V ⊕ K} {g : D K V} {a : K}
    (h : act (σ a) (mark i g) = mark i g) :
    (proj (factors K V) g)⁻¹ * a * proj (factors K V) g ∈ factors K V i := by
  obtain ⟨b,hb⟩ := fixed_mark h
  have he := congrArg (proj (factors K V)) hb
  rw [map_mul,map_mul,map_inv,hs,proj_of] at he
  rw [he]
  exact b.property

include hs in
theorem complement (i : V → Y K V)
    (hi : ∀ (k : K) (v : V), act (σ k) (i v) = i (k • v))
    (hu : ∀ (k : K), k ≠ 1 → ∀ x y : Y K V, act (σ k) x = x → act (σ k) y = y → x = y) :
    let _ := MulAction.compHom (Y K V) σ
    ∀ x ∉ Set.range i, IsCyclic (stabilizer K x) := by
  intro actY x hx
  have inj : Function.Injective σ := Function.LeftInverse.injective (g := proj (factors K V)) hs
  have tr : ∀ y : Y K V, (∀ a : K, act (σ a) y = y → a = 1) → IsCyclic (stabilizer K y) := by
    intro y hy
    rw [(Subgroup.eq_bot_iff_forall _).mpr (fun a h => hy a (mem_stabilizer_iff.mp h))]
    infer_instance
  cases x with
  | core w =>
    exact tr _ (fun a ha => inj ((fixed_core ha).trans (map_one σ).symm))
  | leaf j w hw =>
    rw [leaf_mark] at hx ⊢
    let g := w.prod⁻¹
    let t := proj (factors K V) g
    cases j with
    | inl v =>
      apply tr
      intro a ha
      by_contra hn
      have hh : t⁻¹ * a * t ∈ stabilizer K v := fixed_factor σ hs ha
      rw [mem_stabilizer_iff,mul_smul,mul_smul,inv_smul_eq_iff] at hh
      exact hx ⟨t • v,(hu a hn _ _ ha (by rw [hi,hh])).symm⟩
    | inr k =>
      let H := stabilizer K (mark (.inr k) g)
      let f := (MulAut.conj t⁻¹).toMonoidHom.comp H.subtype
      have hm (a : H) : f a ∈ Subgroup.zpowers k := by
        change t⁻¹ * a.val * (t⁻¹)⁻¹ ∈ Subgroup.zpowers k
        rw [inv_inv]
        exact fixed_factor σ hs (a := a.val) (g := g) (i := .inr k)
          (mem_stabilizer_iff.mp a.property)
      have hf : Function.Injective f := (MulAut.conj t⁻¹).injective.comp H.subtype_injective
      exact isCyclic_of_injective (f.codRestrict _ hm) (fun _ _ h => hf (congrArg Subtype.val h))

end Parafree.Adic.Star

end

/-!
## A tree extending a prescribed action on almost equal functions
-/

noncomputable section

namespace Parafree.Adic.Star

open Monoid.CoprodI MulAction
open scoped Classical

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]


variable {K V I Z : Type} [Group K] [MulAction K V] [MulAction K I] {p : ℕ}

structure Extension (K V : Type) [Group K] [MulAction K V] where
  X : Type
  [action : MulAction K X]
  T : RootedTree X
  [edge : MulAction K T.Edge]
  compatible : T.Compatible K
  free : ∀ e : T.Edge, stabilizer K e = ⊥
  map : V ↪ X
  equivariant : ∀ (k : K) (v : V), map (k • v) = k • map v
  outside : ∀ x ∉ Set.range map, IsCyclic (stabilizer K x)

attribute [instance] Extension.action Extension.edge

theorem extend [Finite Z] [Countable K] (hp : p.Prime) (W : Almost.World K V I Z)
    (hf : NoFiniteSubgroups K) (hr : ResiduallyP K p) : Nonempty (Extension K V) := by
  let s := OrbitSection.choose K V
  obtain ⟨σ,hσ⟩ := Patching.prime_gauge hp W (liftAction s) hf hr onto (rigid _ hf)
  have hs : ∀ k, proj (factors K V) (σ k) = k := hσ.proj
  obtain ⟨P,hp',he⟩ := hσ.gauge
  have inj := Function.LeftInverse.injective (g := proj (factors K V)) (f := σ) hs
  let _ := MulAction.compHom (Y K V) σ
  obtain ⟨ae,hc,hfree⟩ := edges σ inj
  have hi := image_equivariant s (σ := σ) (P := P) he
  refine ⟨⟨Y K V,tree _,hc,hfree,⟨image s P,image_inj s hp'⟩,
    fun k v => (hi k v).symm,?_⟩⟩
  exact complement σ hs (image s P) hi (fun _ hg _ _ hx hy =>
    unique_fixed _ hc hf hfree hg hx hy)

theorem Extension.stab (E : Extension K V) (v : V) :
    stabilizer K (E.map v) = stabilizer K v := by
  ext g
  rw [mem_stabilizer_iff,mem_stabilizer_iff,← E.equivariant,E.map.injective.eq_iff]

theorem Extension.fixed (E : Extension K V) (hf : NoFiniteSubgroups K)
    {A : Subgroup K} (ha : A ≠ ⊥) {v : V} (hv : A ≤ stabilizer K v) (x : E.X) :
    A ≤ stabilizer K x ↔ x = E.map v := by
  rw [← E.stab v] at hv
  refine ⟨fun hx => ?_,fun h => h.symm ▸ hv⟩
  obtain ⟨g,hg,hne⟩ : ∃ g ∈ A, g ≠ (1 : K) := by
    by_contra! h
    exact ha ((Subgroup.eq_bot_iff_forall _).mpr h)
  exact unique_fixed _ E.compatible hf E.free hne (mem_stabilizer_iff.mp (hx hg))
    (mem_stabilizer_iff.mp (hv hg))

end Parafree.Adic.Star

end
