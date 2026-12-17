module

public import Parafree.HmlTheoremA
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The integral Kronecker pairing in degree two on mathlib cocycles
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.UCT

open CategoryTheory Surface Coeff Finsupp groupHomology

variable {G : Type} [Group G]

abbrev Tr (G : Type) [Group G] := Surface.trivial ℤ G
abbrev Z (G : Type) [Group G] := groupCohomology.cocycles₂ (Tr G)
abbrev H (G : Type) [Group G] := groupCohomology.H2 (Tr G)
abbrev π (G : Type) [Group G] := (groupCohomology.H2π (Tr G)).hom
abbrev dual (G : Type) [Group G] := second ℤ G →ₗ[ℤ] ℤ

theorem onto (G : Type) [Group G] : Function.Surjective (π G) :=
  (ModuleCat.epi_iff_surjective (groupCohomology.H2π (Tr G))).mp inferInstance

def ev (c : Z G) : (G × G →₀ ℤ) →ₗ[ℤ] ℤ :=
  integrate ℤ (fun x y => c (x,y))

theorem ev_single (c : Z G) (x y : G) : ev c (single (x,y) 1) = c (x,y) := by
  rw [ev,integrate,linearCombination_single,one_smul]

theorem ev_add (a b : Z G) (v : G × G →₀ ℤ) : ev (a+b) v = ev a v + ev b v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add,map_add,map_add,hv,hw,add_add_add_comm]
  | single i r =>
    change linearCombination ℤ (fun z => a z + b z) (single i r) = _
    simp only [ev,integrate,linearCombination_single,smul_add]

theorem on_cycles (c : Z G) :
    ∃ l : dual G, ∀ z : cycles₂ (Tr G), l (pi₂ _ z) = ev c z.val := by
  have hc : Surface.Closed (fun x y => c (x,y)) :=
    (groupCohomology.mem_cocycles₂_def _).mp c.property
  refine Induce.descend (H2π (Tr G)).hom (pi₂_surj _)
    ((ev c).comp (cycles₂ (Tr G)).subtype) ?_
  intro z hz
  exact kills_boundary ℤ hc ((pi₂_kernel z).mp hz)

def pairing : Z G →ₗ[ℤ] dual G :=
  overZ (AddMonoidHom.mk' (fun c : Z G => (on_cycles c).choose) (by
    intro a b
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := pi₂_surj (Tr G) x
    rw [LinearMap.add_apply,(on_cycles _).choose_spec,(on_cycles _).choose_spec,
      (on_cycles _).choose_spec,ev_add]))

theorem pairing_apply (c : Z G) (z : cycles₂ (Tr G)) :
    pairing c (pi₂ _ z) = ev c z.val := (on_cycles c).choose_spec z

end Parafree.Pro.Homology.Revised.UCT

end

/-!
## Characterizing coboundaries by vanishing against every integral cycle
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.UCT

open CategoryTheory Surface Coeff Finsupp groupHomology

variable {G : Type} [Group G]

theorem exact_trivial_pair (c : Z G) (f : G → ℤ)
    (hf : ∀ x y, c (x,y) = f y - f (x*y) + f x)
    (v : G × G →₀ ℤ) : ev c v = linearCombination ℤ f (bd G v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add,map_add,map_add,hv,hw]
  | single i r =>
    change ev c (single i r) = linearCombination ℤ f (d₂₁ (Tr G) (single i r))
    rw [d₂₁_single]
    change ev c (single i r) =
      linearCombination ℤ f (single i.2 r - single (i.1*i.2) r + single i.1 r)
    simp only [ev,integrate,linearCombination_single,map_add,map_sub,hf,smul_add,smul_sub]

theorem pairing_zero {c : Z G} (h : π G c = 0) : pairing c = 0 := by
  obtain ⟨f,hf⟩ := (groupCohomology.H2π_eq_zero_iff c).mp h
  have he (x y : G) : c (x,y) = f y - f (x*y) + f x :=
    (congrFun hf (x,y)).symm
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := pi₂_surj (Tr G) x
  rw [pairing_apply,exact_trivial_pair c f he,show bd G z.val = 0 from z.property,map_zero]
  rfl

theorem class_zero [Module.Free ℤ (Ab G)] {c : Z G} (h : pairing c = 0) :
    π G c = 0 := by
  obtain ⟨t,ht⟩ := partial_inverse G
  let s : Coeff.Split G := ⟨t,ht⟩
  let f (x : G) := ev c (t (single x 1))
  apply (groupCohomology.H2π_eq_zero_iff c).mpr
  refine ⟨f,funext ?_⟩
  rintro ⟨x,y⟩
  let v : G × G →₀ ℤ := single (x,y) 1
  have hz : ev c (v-t (bd G v)) = 0 := by
    have := pairing_apply c (s.project v)
    rw [h] at this
    exact this.symm
  rw [map_sub,sub_eq_zero] at hz
  have hd : bd G v = single y 1 - single (x*y) 1 + single x 1 :=
    d₂₁_single (A := Tr G) (x,y) 1
  rw [hd,map_add,map_sub,map_add,map_sub] at hz
  change f y - f (x*y) + f x = c (x,y)
  exact hz.symm.trans (ev_single c x y)

end Parafree.Pro.Homology.Revised.UCT

end

/-!
## Every functional on second homology is represented by a cocycle
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.UCT

open CategoryTheory Surface Coeff Finsupp groupHomology

variable {G : Type} [Group G]

set_option maxHeartbeats 650000 in
theorem lifts [Module.Free ℤ (Ab G)] (l : dual G) :
    ∃ c : Z G, ∀ z : cycles₂ (Tr G), ev c z.val = l (pi₂ _ z) := by
  obtain ⟨t,ht⟩ := partial_inverse G
  let s : Coeff.Split G := ⟨t,ht⟩
  let a := (H2π (Tr G)).hom
  let g := l.comp (a.comp (overZ s.project))
  have hg (z : cycles₂ (Tr G)) : g z.val = l (pi₂ _ z) := by
    change l (a (s.project z.val)) = _
    rw [s.project_cycle]
    rfl
  let c (v : G × G) := g (single v 1)
  have hc : c ∈ Z G := by
    apply (groupCohomology.mem_cocycles₂_def _).mpr
    intro x y w
    let u : G × G × G →₀ ℤ := single (x,y,w) 1
    let z : cycles₂ (Tr G) := ⟨d₃₂ (Tr G) u,d₃₂_apply_mem_cycles₂ (A := Tr G) u⟩
    have hz : pi₂ _ z = 0 := (pi₂_kernel z).mpr ⟨u,rfl⟩
    have he := (hg z).trans ((congrArg l hz).trans (map_zero _))
    change g (d₃₂ (Tr G) (single (x,y,w) 1)) = 0 at he
    rw [d₃₂_single] at he
    change g (single (y,w) 1 - single (x*y,w) 1 + single (x,y*w) 1 - single (x,y) 1) = 0 at he
    rw [map_sub,map_add,map_sub] at he
    exact he
  let b : Z G := ⟨c,hc⟩
  have he : ev b = g := by
    apply LinearMap.ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | single i r =>
      have hr : single i r = r • (single i 1 : G × G →₀ ℤ) := by simp
      rcases i with ⟨x,y⟩
      rw [hr,map_smul,map_smul,ev_single b x y]
      rfl
  exact ⟨b,fun z => by rw [he,hg]⟩

theorem duality (G : Type) [Group G] [Module.Free ℤ (Ab G)] :
    Nonempty (H G ≃ₗ[ℤ] dual G) := by
  obtain ⟨f,hf⟩ := Induce.descend (π G) (onto G) pairing
    (fun _ hx => LinearMap.mem_ker.mpr (pairing_zero (LinearMap.mem_ker.mp hx)))
  refine ⟨LinearEquiv.ofBijective f ⟨?_,?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c,rfl⟩ := onto G x
    exact class_zero ((hf c).symm.trans hx)
  intro l
  obtain ⟨c,hc⟩ := lifts l
  refine ⟨π G c,?_⟩
  rw [hf]
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := pi₂_surj (Tr G) x
  exact (pairing_apply c z).trans (hc z)

end Parafree.Pro.Homology.Revised.UCT

end

/-!
## The cohomology product and trivial coefficient formula of Section 5
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.UCT

open CategoryTheory Surface Coeff Finsupp groupHomology

variable {G : Type} [Group G]

theorem product (α : Type) [Finite α] [Nontrivial α] :
    Nonempty (groupCohomology (Tr (P α)) 2 ≃ₗ[ℤ] (Family.Bits → ℤ)) := by
  let _ := Coeff.ab_free α
  let _ := free_second (G := P α) (Resolution.completion_pd α)
  obtain ⟨f⟩ := duality (P α)
  obtain ⟨e⟩ := Branches.rank_of_free_finite α
  let b := Module.Basis.ofRepr e
  exact ⟨f.trans (b.constr ℤ).symm⟩

theorem section_five (α : Type) [Finite α] [Nontrivial α] :
    Nonempty (groupCohomology (Tr (P α)) 2 ≃ₗ[ℤ] (Family.Bits → ℤ)) ∧
    ∀ (V : Type) [AddCommGroup V],
      Nonempty (groupHomology (Rep.trivial ℤ (P α) V) 2 ≃ₗ[ℤ]
        TensorProduct ℤ (second ℤ (P α)) V) :=
  ⟨product α,fun V _ => ⟨(Coeff.completion ℤ V α).symm.toIntLinearEquiv⟩⟩

end Parafree.Pro.Homology.Revised.UCT

end
