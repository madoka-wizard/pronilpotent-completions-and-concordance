module

public import Parafree.HmlAsphericalBase
public import Parafree.HmlCorollaryBOne
public import Parafree.HmlTheoremE
public import Parafree.HmlHowson
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Theorem B and its finite classifying space
-/

noncomputable section

namespace Parafree.Pro

open CategoryTheory Classifying

universe u

variable {α G : Type u} [Group G] {e : G →* P α}

theorem no_torsion (he : Function.Injective e) : NoTorsion G :=
  fun _ _ hn h => eq_one_of_pow_eq_one_of_residually_all_primes (residual_sub he) hn h

theorem finite_classifying [Group.FG G] (he : Function.Injective e) : FiniteModel G :=
  rips (hyperbolic_special he).1.thin_triangles (no_torsion he)

/-- Theorem B. The dimension statement is for the integral trivial module.
The finite classifying space is given by the simplicial covering model. -/
theorem theoremB [Group.FG G] (he : Function.Injective e) :
    (Nontrivial G → ∀ p : ℕ, p.Prime → HasFreeKernelCover G p) ∧
    WordHyperbolic G ∧ LocallyQuasiconvex G ∧ VirtuallyCompactSpecial G ∧
    Group.IsFinitelyPresented G ∧ FiniteModel G ∧
    HasProjectiveDimensionLT (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) 3 ∧
    (∃ N : ℕ, 0 < N ∧ ∃ f : G →* Matrix.GeneralLinearGroup (Fin N) ℤ, Function.Injective f) := by
  obtain ⟨h,s⟩ := hyperbolic_special he
  exact ⟨fun _ _ hp => local_cover he hp,h,locally_quasiconvex he,s,h.fp,
    rips h.thin_triangles (no_torsion he),Homology.local_pd _ he,s.integrallyLinear.positive⟩

theorem FreeQuotients.finite_classifying [Group.FG G] (h : FreeQuotients G α)
    (hs : (⨅ n, lowerCentral G n) = ⊥) : FiniteModel G := by
  obtain ⟨e,he⟩ := h.embed hs
  exact Pro.finite_classifying he

end Parafree.Pro

end

/-!
## Corollary B.2, including every finite-generation case of an arbitrary basis
-/

noncomputable section

namespace Parafree.Pro

universe u

variable {α G L : Type u} [Group G] [Group L] {n : ℕ}

open CategoryTheory CategoryTheory.Limits Classifying

theorem FreeQuotients.finite_rank [Group.FG G] (h : FreeQuotients G α) : Finite α := by
  classical
  obtain ⟨e⟩ := h 1
  let _ := Group.fg_of_surjective (f := quot G 1) (QuotientGroup.mk'_surjective _)
  let _ := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  let _ : Finite (Stage (FreeGroup α) 1 →* Cp 2) := finite_hom_of_fg
  let v (i j : α) : Cp 2 := Multiplicative.ofAdd (if i = j then 1 else 0)
  let f (i : α) : Stage (FreeGroup α) 1 →* Cp 2 :=
    QuotientGroup.lift _ (FreeGroup.lift (v i))
      (lowerCentral_le_ker _ (Subgroup.lowerCentralSeries_one_eq_bot_iff.mpr inferInstance))
  apply Finite.of_injective f
  intro i j he
  by_contra hn
  have hh := DFunLike.congr_fun he (quot _ 1 (FreeGroup.of i))
  change FreeGroup.lift (v i) (FreeGroup.of i) = FreeGroup.lift (v j) (FreeGroup.of i) at hh
  rw [FreeGroup.lift_apply_of,FreeGroup.lift_apply_of] at hh
  have hw := congrArg Multiplicative.toAdd hh
  simp [v, Ne.symm hn] at hw

theorem FreeQuotients.parafree [Group.FG G] (h : FreeQuotients G α)
    (hs : (⨅ n, lowerCentral G n) = ⊥) : ∃ r, IsParafree G r := by
  let _ := h.finite_rank
  obtain ⟨r,⟨b⟩⟩ := Finite.exists_equiv_fin α
  let f := FreeGroup.freeGroupCongr b
  refine ⟨r,hs,?_⟩
  intro n
  exact ⟨(h n).some.trans (QuotientGroup.congr _ _ f
    (Magnus.map_lower f.toMonoidHom f.surjective n))⟩

theorem FreeQuotients.corollaryB2 [Group.FG G] (h : FreeQuotients G α)
    (hs : (⨅ n, lowerCentral G n) = ⊥) :
    FiniteModel G ∧
    HasProjectiveDimensionLT (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) 3 ∧
    ∀ j : ℕ, 2 ≤ j → IsZero (groupHomology (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) j) := by
  obtain ⟨r,hr⟩ := h.parafree hs
  obtain ⟨e,he⟩ := h.embed hs
  exact ⟨Pro.finite_classifying he,Homology.local_pd _ he,hr.full_theorem.2.1⟩

end Parafree.Pro

end

/-!
## Theorem E and Corollary B.2 with finite simplicial classifying spaces
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised

open Acyclic CategoryTheory CategoryTheory.Limits Classifying
open scoped commutatorElement

variable {G : Type} [Group G] {m : ℕ}

theorem corollaryB2 [Group.FG G] (h : IsParafree G m) :
    FiniteModel G ∧ HasProjectiveDimensionLT (Rep.trivial ℤ G ℤ) 3 ∧
    ∀ n : ℕ, 2 ≤ n → IsZero (groupHomology (Surface.trivial ℤ G) n) :=
  ⟨h.free_quotients.finite_classifying h.1,parafree_pd h ℤ,parafree_homology h⟩

/-- All conclusions of E. No compatibility or residual nilpotence
assumption is needed. The closure equality is independent of the model. -/
theorem theoremE [Group.FG G] (h : Genus G m) :
    FiniteModel (red G) ∧ IsParafree (red G) m ∧ Group.IsFinitelyPresented (red G) ∧
    HasProjectiveDimensionLT (Rep.trivial ℤ (red G) ℤ) 3 ∧
    (∀ n : ℕ, 2 ≤ n → IsZero (groupHomology (Surface.trivial ℤ (red G)) n)) ∧
    (residual G).IsFinitelyNormallyGenerated ∧ ⁅(⊤ : Subgroup G),residual G⁆ = residual G ∧
    AlgebraicClosure (canonical .algebraic G) ∧ IsClosure (canonical .acyclic G) ∧
    ∀ (D : Type) [Group D] (j : G →* D), AlgebraicClosure j ∨ IsClosure j → j.ker = residual G :=
  ⟨(corollaryB2 h.parafree).1,theoremE_groups h⟩

end Parafree.Pro.Homology.Revised

end

/-!
## A long common conjugate places two cosets at bounded distance
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open Coherence Coherence.Metric
open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {H K : Subgroup G}

theorem Quasiconvex.translate (C : Cayley G α) (h : C.Quasiconvex H)
    (g : G) : C.Quasiconvex ((g * ·) '' (H : Set G)) := by
  obtain ⟨D,hd⟩ := h
  refine ⟨D,?_⟩
  rintro _ _ S ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ hs p hp
  have hh : C.Side a b ((g⁻¹ * ·) '' S) := by
    unfold Side at hs
    rw [C.dist_left] at hs
    simpa only [inv_mul_cancel_left] using hs.translate g⁻¹
  obtain ⟨x,hx,hx'⟩ := hd ha hb hh _ ⟨p,hp,rfl⟩
  refine ⟨_,⟨x,hx,rfl⟩,?_⟩
  simpa only [mul_inv_cancel_left] using (C.dist_left g (g⁻¹*p) x).trans_le hx'

theorem ThinTriangles.opposite (h : C.ThinTriangles k)
    (hs : C.Side a b S) (ht : C.Side c d T) (hp : p ∈ S)
    (hl : C.dist a c + 2*k < C.dist a p)
    (hr : C.dist b d + 2*k < C.dist b p) :
    ∃ q ∈ T, C.dist p q ≤ 2*k := by
  obtain ⟨A,hA⟩ := C.shortest a c
  obtain ⟨B,hB⟩ := C.shortest b c
  obtain ⟨V,hV⟩ := C.shortest b d
  obtain ⟨x,hx,hx'⟩ := h _ _ _ _ _ _ hs hA hB p hp
  rcases hx with hx|hx
  · have := hA.via hx
    have := C.tri a x p
    rw [C.symm x p] at this
    omega
  obtain ⟨q,hq,hq'⟩ := h _ _ _ _ _ _ hB hV ht x hx
  have := C.tri p x q
  rcases hq with hq|hq
  · have := hV.via hq
    have := C.tri b q p
    rw [C.symm q p] at this
    omega
  exact ⟨q,hq,by omega⟩

theorem powers_far [Finite α] (C : Cayley G α)
    (ht : ∀ n : ℕ, 0 < n → x^n ≠ 1) (D : ℕ) : ∃ n : ℕ, D < C.dist 1 (x^n) := by
  by_contra! h
  let _ := (C.finite_ball 1 D).to_subtype
  obtain ⟨i,j,hi,he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n => (⟨x^n,h n⟩ : {y | C.dist 1 y ≤ D}))
  have hh {i j : ℕ} (hij : i < j) (hf : x^i = x^j) : False := by
    apply ht (j-i) (by omega)
    apply mul_right_cancel (b := x^i)
    rw [← pow_add,Nat.sub_add_cancel hij.le,one_mul,hf]
  exact (lt_or_gt_of_ne hi).elim (fun h => hh h (congrArg Subtype.val he))
    (fun h => hh h (congrArg Subtype.val he.symm))

end Parafree.Dehn.Cayley

end

/-!
## Finitely many double cosets with nontrivial intersection
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open Coherence Coherence.Metric
open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {H K : Subgroup G}

open Classifying

/-- The same quasiconvexity constant works on all translates. -/
theorem translated_gap {g : G}
    (h : ∀ {a b S}, a ∈ H → b ∈ H → C.Side a b S → C.Gap D S H)
    (ht : C.Side g (g*x) T) (hx : x ∈ H) (hp : p ∈ T) :
    ∃ b ∈ H, C.dist p (g*b) ≤ D := by
  have hh : C.Side 1 x ((g⁻¹ * ·) '' T) := by
    have he : C.dist g (g*x) = C.dist 1 x := by simpa using C.dist_left g 1 x
    unfold Side at ht
    rw [he] at ht
    simpa only [inv_mul_cancel,inv_mul_cancel_left] using ht.translate g⁻¹
  obtain ⟨b,hb,hb'⟩ := h H.one_mem hx hh _ ⟨p,hp,rfl⟩
  exact ⟨b,hb,by simpa only [mul_inv_cancel_left] using (C.dist_left g _ _).trans_le hb'⟩

theorem ThinTriangles.double_cosets [Finite α] (h : C.ThinTriangles k)
    (ht : NoTorsion G) (hh : C.Quasiconvex H) :
    ∃ S : Set G, S.Finite ∧
      ∀ g x : G, x ∈ H → x ≠ 1 → g*x*g⁻¹ ∈ H → ∃ a ∈ H, ∃ b ∈ H, a⁻¹*g*b ∈ S := by
  obtain ⟨D,hq⟩ := hh
  refine ⟨_,C.finite_ball 1 (D+2*k+D),?_⟩
  intro g x hx hx' hy
  let y := g*x*g⁻¹
  have hne : y ≠ 1 := fun e => hx' (by
    have he := congrArg (fun z => g⁻¹*z*g) e
    simpa [y,mul_assoc] using he)
  obtain ⟨n,hn⟩ := C.powers_far (x := y)
    (fun n hpos he => hne (ht y n hpos he)) (2*(C.dist 1 g+2*k+1))
  have he : g*x^n = y^n*g := by
    have hpow : y^n = g*x^n*g⁻¹ := map_pow (MulAut.conj g) x n |>.symm
    rw [hpow,inv_mul_cancel_right]
  obtain ⟨S,hS⟩ := C.shortest 1 (y^n)
  obtain ⟨T,hT⟩ := C.shortest g (g*x^n)
  obtain ⟨p,hp,hp'⟩ := hS.point (i := C.dist 1 g+2*k+1) (by omega)
  have he' : C.dist (y^n) (g*x^n) = C.dist 1 g := by
    rw [he]
    simpa using C.dist_left (y^n) 1 g
  obtain ⟨q,hq',heq⟩ := h.opposite hS hT hp (by omega) (by
    have := hS.via hp
    rw [C.symm (y^n) p]
    omega)
  obtain ⟨a,ha,ha'⟩ := hq H.one_mem (H.pow_mem hy n) hS p hp
  obtain ⟨b,hb,hb'⟩ := translated_gap hq hT (H.pow_mem hx n) hq'
  refine ⟨a,ha,b,hb,?_⟩
  change C.dist 1 (a⁻¹*g*b) ≤ _
  rw [mul_assoc,dist_diff]
  have := C.tri a p q
  have := C.tri a q (g*b)
  rw [C.symm p a] at ha'
  omega

end Parafree.Dehn.Cayley

end

/-!
## Normal subgroups, kernels, and ascending endomorphisms
-/

noncomputable section

namespace Parafree.Pro

open Coherence Classifying

universe u v

variable {α G : Type u} [Group G] {e : G →* P α} {H : Subgroup G} {Q : Type v} [Group Q]

theorem finite_return_image [Group.FG G] (he : Function.Injective e)
    (hh : H.FG) {φ : G →* Q} (hφ : H ≤ φ.ker) :
    ∃ T : Set Q, T.Finite ∧
      ∀ g x : G, x ∈ H → x ≠ 1 → g*x*g⁻¹ ∈ H → φ g ∈ T := by
  obtain ⟨β,hβ,C,k,ht,hq⟩ := locally_quasiconvex he
  obtain ⟨S,hs,hr⟩ := ht.double_cosets (no_torsion he) (hq _ hh)
  refine ⟨φ '' S,hs.image _,?_⟩
  intro g x hx hx' hy
  obtain ⟨a,ha,b,hb,hb'⟩ := hr g x hx hx' hy
  exact ⟨_,hb',by rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp (hφ ha),
    MonoidHom.mem_ker.mp (hφ hb),inv_one,one_mul,mul_one]⟩

theorem normal_index [Group.FG G] (he : Function.Injective e)
    [hn : H.Normal] (hh : H.FG) (hx : H ≠ ⊥) : H.FiniteIndex := by
  obtain ⟨x,hx,hx'⟩ := Factor.some_nontrivial hx
  obtain ⟨T,ht,hg⟩ := finite_return_image he hh (φ := QuotientGroup.mk' H)
    (by rw [QuotientGroup.ker_mk'])
  have ht' : (Set.univ : Set (G ⧸ H)) ⊆ T := by
    intro q _
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective H q
    exact hg g x hx hx' (hn.conj_mem _ hx _)
  let _ := Set.finite_univ_iff.mp (ht.subset ht')
  exact Subgroup.finiteIndex_of_finite_quotient

theorem no_mapping_torus [Group.FG G] (he : Function.Injective e)
    (hh : H.FG) (hx : H ≠ ⊥) {χ : G →* Multiplicative ℤ} (hχ : H ≤ χ.ker)
    {t : G} (ht : χ t ≠ 1) (ha : ∀ x ∈ H, t*x*t⁻¹ ∈ H) : False := by
  obtain ⟨x,hx,hx'⟩ := Factor.some_nontrivial hx
  obtain ⟨T,ht',hg⟩ := finite_return_image he hh hχ
  have hn : (χ t).toAdd ≠ 0 := fun h => ht (Multiplicative.toAdd.injective h)
  have hi : Function.Injective (fun n : ℕ => χ (t^n)) := by
    intro i j h
    have hu := congrArg Multiplicative.toAdd h
    simp only [map_pow,toAdd_pow,nsmul_eq_mul] at hu
    exact Int.ofNat_injective (mul_right_cancel₀ hn hu)
  apply Set.infinite_range_of_injective hi
  apply ht'.subset
  rintro _ ⟨n,rfl⟩
  apply hg _ x hx hx'
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_inv_rev,mul_assoc t (t^n),← mul_assoc,← mul_assoc]
    simpa only [mul_assoc] using ha _ ih

theorem kernel_infinite [Group.FG G] (he : Function.Injective e)
    {χ : G →* Multiplicative ℤ} (hχ : Function.Surjective χ) :
    χ.ker = ⊥ ∨ ¬ Group.FG χ.ker := by
  by_cases hk : χ.ker = ⊥
  · exact Or.inl hk
  right
  intro hf
  let s := Splitting.choose hχ
  exact no_mapping_torus he ((Group.fg_iff_subgroup_fg _).mp hf) hk
    (χ := χ) le_rfl (t := s.t)
    (fun h => by have ht := s.ht;rw [h,toAdd_one] at ht;omega)
    (fun x hx => (inferInstance : χ.ker.Normal).conj_mem _ hx _)

end Parafree.Pro

end
