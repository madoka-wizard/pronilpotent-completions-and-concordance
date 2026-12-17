module

public import Parafree.HomologicalBounds
import Lean.Elab.Tactic.Omega

/-!
# The projective dimension bound in the second variable of Tor
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive

universe u v w z

section Resolution

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type w} [Category.{z} D] [Abelian D]
  {A B E : C} {f : A ⟶ B} {g : B ⟶ E} {h : f ≫ g = 0}

/-- Removing the codomain of a differential gives a short exact sequence. -/
theorem kernel_sequence (hex : (ShortComplex.mk f g h).Exact) :
    (ShortComplex.mk (kernel.ι f) (kernel.lift g f h)
      (by rw [← cancel_mono (kernel.ι g), assoc, kernel.lift_ι, kernel.condition,
        zero_comp])).ShortExact := by
  let q := kernel.lift g f h
  have he : Epi q := hex.epi_kernelLift
  have hz : kernel.ι f ≫ q = 0 := by
    rw [← cancel_mono (kernel.ι g), assoc, kernel.lift_ι, kernel.condition, zero_comp]
  let S := ShortComplex.mk (kernel.ι f) q hz
  let T := ShortComplex.mk _ _ (kernel.condition f)
  let a : S ⟶ T := ShortComplex.homMk (𝟙 _) (𝟙 _) (kernel.ι g)
    (id_comp _ |>.trans (comp_id _).symm)
    (by change 𝟙 _ ≫ f = kernel.lift g f h ≫ kernel.ι g; rw [id_comp,kernel.lift_ι])
  have : Epi a.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso a.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono a.τ₃ := inferInstanceAs (Mono (kernel.ι g))
  exact { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mpr (ShortComplex.exact_kernel f) }

variable {X : C} (R : ProjectiveResolution X)

/-- At the second syzygy the projective dimension bound gives a projective object. -/
theorem second_projective (hX : HasProjectiveDimensionLT X 3) :
    Projective (kernel (R.complex.d 1 0)) := by
  have hs : (ShortComplex.mk _ _ (kernel.condition (R.π.f 0))).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  have hk : HasProjectiveDimensionLT (kernel (R.π.f 0)) 2 :=
    (hs.hasProjectiveDimensionLT_X₃_iff 1 (R.projective 0)).mp hX
  exact projective_iff_hasProjectiveDimensionLT_one.mpr
    (((kernel_sequence R.exact₀).hasProjectiveDimensionLT_X₃_iff 0
      (R.projective 1)).mp hk)

/-- In each degree at least three, construct the two relevant components of
a contracting homotopy. No hypothesis on the exactness of the functor is needed. -/
theorem contraction (hX : HasProjectiveDimensionLT X 3) (n : ℕ) :
    ∃ (s : R.complex.X (n+2) ⟶ R.complex.X (n+3))
      (t : R.complex.X (n+3) ⟶ R.complex.X (n+4)),
      t ≫ R.complex.d (n+4) (n+3) =
        𝟙 _ - R.complex.d (n+3) (n+2) ≫ s := by
  suffices hh : ∃ s : R.complex.X (n+2) ⟶ R.complex.X (n+3),
      R.complex.d (n+3) (n+2) ≫ s ≫ R.complex.d (n+3) (n+2) =
        R.complex.d (n+3) (n+2) by
    obtain ⟨s,hs⟩ := hh
    have hz : (𝟙 _ - R.complex.d (n+3) (n+2) ≫ s) ≫ R.complex.d (n+3) (n+2) = 0 := by
      rw [sub_comp,id_comp,assoc,hs,sub_self]
    exact ⟨s,_,(R.exact_succ (n+2)).liftFromProjective_comp _ hz⟩
  induction n with
  | zero =>
    let d := R.complex.d 2 1
    let a := R.complex.d 1 0
    let b := R.complex.d 3 2
    have ha := second_projective R hX
    let q := kernel.lift a d (R.complex.d_comp_d 2 1 0)
    have hq : Epi q := (R.exact_succ 0).epi_kernelLift
    let i := Projective.factorThru (𝟙 (kernel a)) q
    have hi : i ≫ q = 𝟙 _ := Projective.factorThru_comp _ _
    have hd : q ≫ kernel.ι a = d := kernel.lift_ι _ _ _
    have hb : b ≫ q = 0 := by
      rw [← cancel_mono (kernel.ι a),assoc,hd,zero_comp]
      exact R.complex.d_comp_d _ _ _
    have hz : (𝟙 _ - q ≫ i) ≫ d = 0 := by
      rw [← hd,← assoc,sub_comp,id_comp,assoc,hi,comp_id,sub_self,zero_comp]
    let s := (R.exact_succ 1).liftFromProjective _ hz
    have hs : s ≫ b = 𝟙 _ - q ≫ i := (R.exact_succ 1).liftFromProjective_comp _ hz
    refine ⟨s,?_⟩
    change b ≫ s ≫ b = b
    rw [hs,comp_sub,comp_id,← assoc,hb,zero_comp,sub_zero]
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    let d := R.complex.d (n+3) (n+2)
    let b := R.complex.d (n+4) (n+3)
    have hz : (𝟙 _ - d ≫ s) ≫ d = 0 := by
      rw [sub_comp,id_comp,assoc,hs,sub_self]
    let t := (R.exact_succ (n+2)).liftFromProjective _ hz
    have ht : t ≫ b = 𝟙 _ - d ≫ s :=
      (R.exact_succ (n+2)).liftFromProjective_comp _ hz
    refine ⟨t,?_⟩
    change b ≫ t ≫ b = b
    have hb : b ≫ d = 0 := R.complex.d_comp_d _ _ _
    rw [ht,comp_sub,comp_id,← assoc,hb,zero_comp,sub_zero]

theorem exact_of_contraction (S : ShortComplex D)
    (s : S.X₃ ⟶ S.X₂) (t : S.X₂ ⟶ S.X₁)
    (h : t ≫ S.f = 𝟙 _ - S.g ≫ s) : S.Exact := by
  rw [ShortComplex.exact_iff_iCycles_pOpcycles_zero]
  have hi : S.iCycles ≫ t ≫ S.f = S.iCycles := by
    rw [h,comp_sub,comp_id,← assoc,S.iCycles_g,zero_comp,sub_zero]
  rw [← hi,assoc,assoc,S.f_pOpcycles,comp_zero,comp_zero]

theorem mapped_resolution (F : C ⥤ D) [F.Additive] (hX : HasProjectiveDimensionLT X 3)
    (n : ℕ) :
    IsZero (((F.mapHomologicalComplex _).obj R.complex).homology (n+3)) := by
  obtain ⟨s,t,ht⟩ := contraction R hX n
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (n+4) (n+3) (n+2) (by simp) (by simp)]
  apply exact_of_contraction _ (F.map s) (F.map t)
  change F.map t ≫ F.map (R.complex.d (n+4) (n+3)) =
    𝟙 (F.obj (R.complex.X (n+3))) - F.map (R.complex.d (n+3) (n+2)) ≫ F.map s
  rw [← F.map_comp,ht,F.map_sub,F.map_id,F.map_comp]

end Resolution

/-- Dimension in the second argument of Tor controls *all* coefficient objects. -/
theorem vanishes_of_pd {k G : Type u} [CommRing k] [Group G]
    (hd : HasProjectiveDimensionLT (Rep.trivial k G k) 3)
    (M : Rep.{u} k G) : Bounds.Vanishes M 3 := by
  classical
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm]
  let R := projectiveResolution (Rep.trivial k G k)
  exact (mapped_resolution R ((Rep.coinvariantsTensor k G).obj M) hd m).of_iso
    (groupHomologyIso M (m+3) R)

end Parafree.Pro.Homology
