module

public import Parafree.HmlRelativeBound
public import Parafree.HmlAdicTower
public import Parafree.HmlDeltaMarked
public import Parafree.HmlTheoremA
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Restriction to an arbitrary embedded group and cyclic extensions
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits Bounds
open Pro.Dimension Pro.Homology.Revised.Genus
open scoped MonoidAlgebra

variable {G H : Type} [Group G] [Group H] {X : Rep.{0} ℤ G}

theorem reindex_projective (e : H ≃* G) (X : Rep.{0} ℤ G) (h : Projective X) :
    Projective (Rep.res e.toMonoidHom X) := by
  let L := Rep.resFunctor.{0} (k := ℤ) e.toMonoidHom
  let _ : L.Full := Rep.full_res e.toMonoidHom e.surjective
  let _ : L.EssSurj := by
    refine ⟨fun Y => ⟨Rep.res e.symm.toMonoidHom Y,⟨eqToIso ?_⟩⟩⟩
    change Rep.res (e.symm.toMonoidHom.comp e.toMonoidHom) Y = Y
    rw [show e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id H from
      MonoidHom.ext (fun g => e.symm_apply_apply g)]
    rfl
  let _ : L.IsEquivalence := {}
  exact L.projective_obj X

theorem res_projective (f : H →* G) (hf : Function.Injective f)
    (X : Rep.{0} ℤ G) (h : Projective X) : Projective (Rep.res f X) := by
  exact reindex_projective (MonoidHom.ofInjective hf) (Rep.res f.range.subtype X)
    ((Rep.resFunctor f.range.subtype).projective_obj X)

theorem res_pd (f : H →* G) (hf : Function.Injective f) (X : Rep.{0} ℤ G) {n : ℕ}
    (hn : HasProjectiveDimensionLT X (n+1)) :
    HasProjectiveDimensionLT (Rep.res f X) (n+1) := by
  let L := Rep.resFunctor.{0} (k := ℤ) f
  induction n generalizing X with
  | zero =>
    exact projective_iff_hasProjectiveDimensionLT_one.mp (res_projective f hf X
      (projective_iff_hasProjectiveDimensionLT_one.mpr hn))
  | succ n ih =>
    let g := Projective.π X
    let S := ShortComplex.mk _ _ (CategoryTheory.Limits.kernel.condition g)
    have hs : S.ShortExact := { exact := ShortComplex.exact_kernel g }
    have hb : Projective S.X₂ := inferInstanceAs (Projective (Projective.over X))
    have ht : (S.map L).ShortExact := (Rep.shortExact_res _).mpr hs
    exact (ht.hasProjectiveDimensionLT_X₃_iff n (res_projective f hf S.X₂ hb)).mpr
      (ih S.X₁ ((hs.hasProjectiveDimensionLT_X₃_iff n hb).mp hn))

theorem cyclic_projective {k : Type} [CommRing k] (X : Rep.{0} k G) {χ : G →* Multiplicative ℤ} (s : Splitting χ)
    (h : Projective (Rep.res χ.ker.subtype X)) : HasProjectiveDimensionLT X 2 := by
  let e := Rep.unitIso X
  have he := (Rep.resFunctor χ.ker.subtype).mapIso e ≪≫
    resIso k X.ρ.asModule χ.ker.subtype
  have hp := (module_projective_iff_rep k _ _).mpr (Projective.of_iso he h)
  have hc := cyclic_dimension s hp
  exact @hasProjectiveDimensionLT_of_iso _ _ _ _ _ e.symm 2 hc

theorem cyclic_pd (X : Rep.{0} ℤ G) {χ : G →* Multiplicative ℤ} (s : Splitting χ)
    {n : ℕ} (h : HasProjectiveDimensionLT (Rep.res χ.ker.subtype X) (n+1)) :
    HasProjectiveDimensionLT X (n+2) := by
  let L := Rep.resFunctor.{0} (k := ℤ) χ.ker.subtype
  induction n generalizing X with
  | zero => exact cyclic_projective X s (projective_iff_hasProjectiveDimensionLT_one.mpr h)
  | succ n ih =>
    let g := Projective.π X
    let S := ShortComplex.mk _ _ (CategoryTheory.Limits.kernel.condition g)
    have hs : S.ShortExact := { exact := ShortComplex.exact_kernel g }
    have hb : Projective S.X₂ := inferInstanceAs (Projective (Projective.over X))
    have ht : (S.map L).ShortExact := (Rep.shortExact_res _).mpr hs
    exact (hs.hasProjectiveDimensionLT_X₃_iff (n+1) hb).mpr
      (ih S.X₁ ((ht.hasProjectiveDimensionLT_X₃_iff n (L.projective_obj S.X₂)).mp h))

end Parafree.Adic.Delta

end

/-!
## A finite bound obtained through the successive integral characters
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits Bounds
open Pro.Dimension Pro.Homology.Revised.Genus
open scoped MonoidAlgebra

variable {G H : Type} [Group G] [Group H] {X : Rep.{0} ℤ G}

variable {U K : Subgroup G}

def Bound (X : Rep.{0} ℤ G) (U : Subgroup G) : Prop :=
  ∃ n : ℕ, HasProjectiveDimensionLT (Rep.res U.subtype X) (n+1)

theorem extend_character (χ : U →* Multiplicative ℤ)
    (h : Bound X (Splitting.ambientKernel χ)) : Bound X U := by
  by_cases hn : ∀ x, χ x = 1
  · have he : Splitting.ambientKernel χ = U := by
      refine le_antisymm (Splitting.ambient_le χ) ?_
      exact fun x hx => Subgroup.mem_map.mpr ⟨⟨x,hx⟩,hn _,rfl⟩
    rwa [he] at h
  obtain ⟨φ,⟨s⟩,he⟩ := Coherence.normalize χ hn
  have he' : Splitting.ambientKernel φ = Splitting.ambientKernel χ := by
    unfold Splitting.ambientKernel
    rw [he]
  rw [← he'] at h
  obtain ⟨n,hn⟩ := h
  have hp := res_pd (Splitting.ambientEquiv φ).toMonoidHom (Splitting.ambientEquiv φ).injective _ hn
  exact ⟨n+1,cyclic_pd (Rep.res U.subtype X) s hp⟩

theorem extend_family {ι : Type} (f : ι → U →* Multiplicative ℤ) (S : Finset ι)
    (hK : K ≤ U) (h : ∀ x : U, x.val ∈ K ↔ ∀ i ∈ S, f i x = 1)
    (hb : Bound X K) : Bound X U := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty =>
    have he : U = K := le_antisymm (fun x hx =>
      (h ⟨x,hx⟩).mpr (by simp)) hK
    rwa [he]
  | @insert i S hi ih =>
    let J := Splitting.ambientKernel (f i)
    let e := Subgroup.inclusion (Splitting.ambient_le (f i))
    have hj : K ≤ J := fun x hx => Subgroup.mem_map.mpr
      ⟨⟨x,hK hx⟩,(h ⟨x,hK hx⟩).mp hx i (Finset.mem_insert_self _ _),rfl⟩
    apply extend_character (f i)
    apply ih (fun j => (f j).comp e) hj
    intro x
    have hi' : f i (e x) = 1 := by
      obtain ⟨v,hv,he⟩ := Subgroup.mem_map.mp x.property
      exact (show v = e x from Subtype.ext he) ▸ (show f i v = 1 from hv)
    change (e x).val ∈ K ↔ ∀ j ∈ S, f j (e x) = 1
    rw [h,Finset.forall_mem_insert,hi',eq_self,true_and]


variable {F : Type} [Group F] [Tests F] {p : ℕ} [FreeTests p F] {e : G →* F}

theorem finite_at_top [Group.FG G] (hp : p.Prime) (m : ℕ)
    (hb : Bound X (cores e p m)) : ∃ n : ℕ, HasProjectiveDimensionLT X (n+1) := by
  induction m with
  | zero =>
    obtain ⟨n,hn⟩ := hb
    change HasProjectiveDimensionLT (Rep.res (⊤ : Subgroup G).subtype X) (n+1) at hn
    let ψ : G ≃* (⊤ : Subgroup G) := Subgroup.topEquiv.symm
    exact ⟨n,res_pd ψ.toMonoidHom ψ.injective _ hn⟩
  | succ i ih =>
    let U := steps e p i
    let N := cores e p i
    let _ : U.FiniteIndex := (open_steps e hp i).finiteIndex
    let r := fullKernel (e.comp U.subtype) p
    have hu : N ≤ U := cores_le e p i
    obtain ⟨d,⟨b⟩⟩ := full_free hp (e.comp U.subtype)
    let g := b.toMonoidHom.comp ((QuotientGroup.mk' r).comp (Subgroup.inclusion hu))
    let f (j : Fin d) : N →* Multiplicative ℤ :=
      MonoidHom.mk' (fun x => Multiplicative.ofAdd ((g x).toAdd j)) (by
        intro x y
        rw [map_mul]
        rfl)
    apply ih
    apply extend_family f Finset.univ (cores_desc e p (Nat.le_succ i)) _ hb
    intro x
    rw [cores,coresAt,mem_mapped (hu x.property)]
    have he : g x = 1 ↔ Subgroup.inclusion hu x ∈ r :=
      (map_eq_one_iff b b.injective).trans (QuotientGroup.eq_one_iff _)
    change Subgroup.inclusion hu x ∈ r ↔ _
    rw [← he]
    constructor
    · intro hx j _
      change Multiplicative.ofAdd ((g x).toAdd j) = 1
      rw [hx];rfl
    · intro h
      exact Multiplicative.toAdd.injective (funext fun j =>
        congrArg Multiplicative.toAdd (h j (Finset.mem_univ _)))

end Parafree.Adic.Delta

end

/-!
## Dimension at most one for the centralizers and free orbits
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits MulAction Fractions

variable {G F X : Type} [Group G] [Group F] [MulAction G X] {e : G →* F} {p : ℕ}

open Pro.Dimension Pro.Homology.Revised

theorem trivial_bound [Subsingleton G] {k : Type} [CommRing k] (Y : Rep.{0} k G) (hf : Module.Projective k Y) :
    HasProjectiveDimensionLT Y 2 := by
  have h : HasProjectiveDimensionLT (Rep.trivial k G k) 1 := inferInstance
  have h' := ground_bound Y hf h
  exact hasProjectiveDimensionLT_of_ge Y 1 2 (by decide)

theorem character_bound [Group.FG G] [Tests F] [FreeTests p F] (hp : p.Prime)
    {Y : Rep.{0} ℤ G} {U : Subgroup G} [U.FiniteIndex] {χ : U →* Multiplicative ℤ}
    (hs : Function.Surjective χ) (h : Projective (Rep.res (kernelInclusion χ) Y))
    (m : ℕ) (hl : cores e p m ≤ Splitting.ambientKernel χ) :
    HasProjectiveDimensionLT Y 2 := by
  let a := (Splitting.ambientEquiv χ).symm.toMonoidHom.comp (Subgroup.inclusion hl)
  have hi : Function.Injective a :=
    (Splitting.ambientEquiv χ).symm.injective.comp (Subgroup.inclusion_injective hl)
  have he : (kernelInclusion χ).comp a = (cores e p m).subtype :=
    MonoidHom.ext (fun x => congrArg (fun z : Splitting.ambientKernel χ => z.val)
      ((Splitting.ambientEquiv χ).apply_symm_apply (Subgroup.inclusion hl x)))
  have hb : Projective (Rep.res (cores e p m).subtype Y) := by
    rw [← he]
    exact res_projective a hi _ h
  obtain ⟨n,hn⟩ := finite_at_top (X := Y) (e := e) hp m
    ⟨0,projective_iff_hasProjectiveDimensionLT_one.mp hb⟩
  have hh := cyclic_projective (Rep.res U.subtype Y) (Splitting.choose hs) h
  exact Genus.descend_pd U Y (m := 1) hn hh

theorem marked_bound [Group.FG G] [Tests F] [FreeTests p F] [Nonempty X]
    (hp : p.Prime) (he : Function.Injective e) (B : Marked G X) :
    HasProjectiveDimensionLT (D G X) 2 := by
  cases subsingleton_or_nontrivial G with
  | inl h =>
    let _ := ground_free G X
    exact trivial_bound _ inferInstance
  | inr h =>
    obtain ⟨T,ht,hn⟩ := tower he hp
    let L := T.canonical hp
    have hc : ∀ i, ClosedAt p e (T.N i) := by rw [hn];exact closed_cores e hp
    have hf : ∀ H, OpenAt p e H → ∃ i, T.H i ≤ H := by
      rw [ht]
      exact fun _ h => h.cofinal hp
    obtain ⟨A⟩ := finite_family (T.limitModel hp L).act
      (fun _ _ h => tower_detects he T hp hc hf L h)
    obtain ⟨m,W,⟨R⟩⟩ := prepare (T.system hp L) A
    let _ := countable_fg G
    have hu := at_kernel (rigid he hp) R (residual hp he) B
    apply character_bound (e := e) hp (W.W.surjective W.onto) hu m
    unfold Splitting.ambientKernel
    rw [W.ker_map,← hn]
    exact W.W.le_kernel

end Parafree.Adic.Delta

end
