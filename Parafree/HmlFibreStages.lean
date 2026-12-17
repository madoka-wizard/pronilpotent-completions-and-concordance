module

public import Parafree.HmlFibreUniversal
public import Parafree.HmlLinkImage
public import Parafree.HmlStallingsCochran
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Isomorphisms induced by the inclusion on every lower central quotient
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

variable {B C V : Type} [Group B] [Group C] [Group V]
  {p : B →* Ico.A} {t : C →* Ico.A}
  (hp : Function.Surjective p) (ht : Function.Surjective t)


include hp ht in
theorem stages : Orr.Stages (pull p t).subtype := by
  intro n
  let P := pull p t
  let _ : Group.IsNilpotent (Stage P n) :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨n,nil_stage _ _⟩
  let _ : Group.IsNilpotent (Stage (B × C) n) :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨n,nil_stage _ _⟩
  obtain ⟨k,hk⟩ := extend hp ht (quot P n)
  let u := QuotientGroup.lift (lowerCentral (B × C) n) k
    (lowerCentral_le_ker _ (nil_stage _ _))
  let v := onStage P.subtype n
  have hl : Function.LeftInverse u v := by
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral P n) x
    exact hk g
  have he : v.comp k = quot (B × C) n := by
    apply unique hp ht
    intro g
    rw [MonoidHom.comp_apply,hk]
    rfl
  have hr : Function.RightInverse u v := by
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral (B × C) n) x
    exact DFunLike.congr_fun he g
  exact ⟨hl.injective,hr.surjective⟩

theorem on_quotients : Orr.Stages G.subtype := stages left_onto right_onto

theorem same : Genus.Same G H :=
  fun i => ⟨MulEquiv.ofBijective (onStage G.subtype i) (on_quotients i)⟩

theorem G_nontrivial : ∃ g : G, g ≠ 1 := by
  obtain ⟨g,hg⟩ := common_surj left_onto right_onto Ico.x
  exact ⟨g,fun he => Ico.x_nontrivial (hg.symm.trans
    ((congrArg (common α3 α5) he).trans (map_one _)))⟩

theorem torsion_generators {q : ℕ} [NeZero q] (htf : Classifying.NoTorsion V)
    (f : X q →* V) : f = 1 := by
  apply ext
  intro i
  exact htf _ q (NeZero.pos _) (by rw [← map_pow,basis_pow,map_one])

theorem trivial_image (htf : Classifying.NoTorsion V) (f : H →* V) (x : H) :
    f x = 1 := by
  obtain ⟨a,b⟩ := x
  have hl : f (a,1) = 1 := DFunLike.congr_fun
    (torsion_generators htf (f.comp (MonoidHom.inl _ _))) a
  have hr : f (1,b) = 1 := DFunLike.congr_fun
    (torsion_generators htf (f.comp (MonoidHom.inr _ _))) b
  rw [show (a,b) = (a,1) * (1,b) by simp,map_mul,hl,hr,one_mul]

theorem H_not_RTFN : ¬ Nil.RTFN H := by
  intro h
  obtain ⟨g,hg⟩ := G_nontrivial
  obtain ⟨Q,_,_,htf,f,hf⟩ := h g.val (fun he => hg (Subtype.ext he))
  exact hf (trivial_image htf f _)

theorem G_not_RTFN : ¬ Nil.RTFN G := by
  intro h
  obtain ⟨g,hg⟩ := G_nontrivial
  obtain ⟨Q,_,_,htf,f,hf⟩ := h g hg
  obtain ⟨k,hk⟩ := extend left_onto right_onto f
  exact hf ((hk g).symm.trans (trivial_image htf k _))

end Parafree.Pro.Homology.Revised.Fibre

end

/-!
## Coordinate abelianizations of the two cyclic free products
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

variable {q : ℕ} [NeZero q] {V : Type} [CommGroup V]

abbrev Coords (q : ℕ) := Cp q × Cp q

def entries (q : ℕ) : X q →* Coords q :=
  Monoid.CoprodI.lift (M := family q) (fun i =>
    if i then MonoidHom.inr _ _ else MonoidHom.inl _ _)

omit [NeZero q] in
theorem entries_l (a : Cp q) : entries q (factor q false a) = (a,1) := by
  rw [entries,factor,Monoid.CoprodI.lift_of]
  rfl

omit [NeZero q] in
theorem entries_r (b : Cp q) : entries q (factor q true b) = (1,b) := by
  rw [entries,factor,Monoid.CoprodI.lift_of]
  rfl

def representative (v : Coords q) := factor q false v.1 * factor q true v.2

omit [NeZero q] in
theorem coords_representative (v : Coords q) : entries q (representative v) = v := by
  rw [representative,map_mul,entries_l,entries_r]
  simp

def evaluate (f : X q →* V) : Coords q →* V where
  toFun v := f (representative v)
  map_one' := by simp [representative]
  map_mul' a b := by
    simp only [representative,Prod.fst_mul,Prod.snd_mul,map_mul]
    ac_rfl

theorem evaluate_entries (f : X q →* V) (x : X q) : evaluate f (entries q x) = f x := by
  have he : (evaluate f).comp (entries q) = f := by
    apply ext
    intro i
    cases i
    · rw [MonoidHom.comp_apply,basis,entries_l]
      change f (factor q false (gen q) * factor q true 1) = _
      rw [map_one,mul_one]
    rw [MonoidHom.comp_apply,basis,entries_r]
    change f (factor q false 1 * factor q true (gen q)) = _
    rw [map_one,one_mul]
  exact DFunLike.congr_fun he x

def free_product_ab (q : ℕ) [NeZero q] : Abelianization (X q) ≃* Coords q :=
  MulEquiv.ofBijective (Abelianization.lift (entries q)) (by
    constructor
    · intro x y he
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (commutator (X q)) x
      obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (commutator (X q)) y
      change entries q a = entries q b at he
      exact (evaluate_entries Abelianization.of a).symm.trans
        ((congrArg (evaluate Abelianization.of) he).trans (evaluate_entries _ b))
    exact fun v => ⟨Abelianization.of (representative v),coords_representative _⟩)

abbrev Both := Coords 3 × Coords 5
def total : H →* Both := (entries 3).prodMap (entries 5)

theorem total_rep (f : H →* V) (x : H) :
    f (representative (total x).1,representative (total x).2) = f x := by
  let l := f.comp (MonoidHom.inl (X 3) (X 5))
  let r := f.comp (MonoidHom.inr (X 3) (X 5))
  have he (z : H) : f z = l z.1 * r z.2 := by
    change f z = f (z.1,1) * f (1,z.2)
    rw [← map_mul]
    simp
  rw [he,he x]
  exact congrArg₂ (· * ·) (evaluate_entries l _) (evaluate_entries r _)

def direct_ab : Abelianization H ≃* Both :=
  MulEquiv.ofBijective (Abelianization.lift total) (by
    constructor
    · intro x y he
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (commutator H) x
      obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (commutator H) y
      change total a = total b at he
      change Abelianization.of a = Abelianization.of b
      rw [← total_rep Abelianization.of a,he,total_rep]
    intro v
    exact ⟨Abelianization.of (representative v.1,representative v.2),
      Prod.ext (coords_representative _) (coords_representative _)⟩)

def onAb : Abelianization G ≃* Abelianization H :=
  ((Stallings.firstIso G).symm.trans (MulEquiv.ofBijective (onStage G.subtype 1)
    (on_quotients 1))).trans (Stallings.firstIso H)

theorem onAb_map : onAb.toMonoidHom = Abelianization.map G.subtype := by
  apply MonoidHom.ext
  intro x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (commutator G) x
  rfl

theorem H_ab_finite : Finite (Abelianization H) := Finite.of_equiv Both direct_ab.symm.toEquiv
theorem G_ab_finite : Finite (Abelianization G) :=
  Finite.of_equiv Both (onAb.trans direct_ab).symm.toEquiv

theorem G_h1_finite : Finite (groupHomology.H1 (Orr.trivial G)) := by
  let _ := G_ab_finite
  exact Finite.of_equiv (Ab G) (Orr.first G).symm.toEquiv

open CategoryTheory CategoryTheory.Limits

theorem H1_iso : IsIso (Orr.inducedH G.subtype 1) := by
  have he (x : groupHomology.H1 (Orr.trivial G)) :
      Orr.first H (Orr.inducedH G.subtype 1 x) =
        onAb.toAdditive (Orr.first G x) := by
    obtain ⟨a,rfl⟩ := Orr.letter_surj G x
    rw [Orr.letter_map,Orr.first_letter,Orr.first_letter]
    rfl
  have hm : Mono (Orr.inducedH G.subtype 1) :=
    (ModuleCat.mono_iff_injective _).mpr fun x y h =>
      (Orr.first G).injective (onAb.toAdditive.injective
        ((he x).symm.trans ((congrArg (Orr.first H) h).trans (he y))))
  have hep : Epi (Orr.inducedH G.subtype 1) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    obtain ⟨y,hy⟩ := onAb.toAdditive.surjective (Orr.first H x)
    obtain ⟨z,rfl⟩ := (Orr.first G).surjective y
    exact ⟨z,(Orr.first H).injective ((he z).trans hy)⟩
  exact isIso_of_mono_of_epi _

end Parafree.Pro.Homology.Revised.Fibre

end
