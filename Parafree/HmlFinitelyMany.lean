module

public import Parafree.ProCharacters
import Lean.Elab.Tactic.Omega

/-!
# A finite free factor retaining any specified open subgroup
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Retraction

universe u

variable {α G : Type u} [Group G]

open scoped Classical in
def cut (S : Finset α) : FreeGroup α →* FreeGroup S :=
  FreeGroup.lift fun a => if h : a ∈ S then FreeGroup.of (⟨a,h⟩ : S) else 1

def put (S : Finset α) : FreeGroup S →* FreeGroup α :=
  FreeGroup.lift fun a => FreeGroup.of a.val

theorem put_cut (S : Finset α) {a : α} (ha : a ∈ S) :
    put S (cut S (FreeGroup.of a)) = FreeGroup.of a := by
  classical
  simp [put,cut,ha]

theorem split (S : Finset α) : Function.LeftInverse (induced (cut S)) (induced (put S)) := by
  classical
  apply induced_leftInverse
  have he : (cut S).comp (put S) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    simp [put,cut,i.property]
  exact fun g => DFunLike.congr_fun he g

theorem supports (x : P α) (n : ℕ) :
    ∃ S : Finset α, ∀ T : Finset α, S ⊆ T →
      proj _ n (induced (put T) (induced (cut T) x)) = proj _ n x := by
  obtain ⟨a,ha⟩ := approx x n
  obtain ⟨S,hS⟩ := finite_letters a
  refine ⟨S,fun T hT => ?_⟩
  have he : put T (cut T a) = a :=
    hS ((put T).comp (cut T)) (fun _ hi => put_cut T (hT hi))
  rw [proj_induced,proj_induced,ha _ le_rfl,onStage_quot,onStage_quot,he]

theorem uniform [Group.FG G] (e : G →* P α) (n : ℕ) :
    ∃ S : Finset α, ∀ x : G, proj _ n (induced (put S) (induced (cut S) (e x))) =
      proj _ n (e x) := by
  classical
  obtain ⟨J,hJ,hfin⟩ := (Group.fg_iff (G := G)).mp inferInstance
  choose T hT using fun x => supports (e x) n
  let S := hfin.toFinset.biUnion T
  let f := (proj _ n).comp ((induced (put S)).comp ((induced (cut S)).comp e))
  let g := (proj _ n).comp e
  have hk : J ⊆ f.eqLocus g := by
    intro a ha
    exact hT a S fun i hi => Finset.mem_biUnion.mpr ⟨a,hfin.mem_toFinset.mpr ha,hi⟩
  have ht := (Subgroup.closure_le _).mpr hk
  rw [hJ] at ht
  exact ⟨S,fun x => ht (Subgroup.mem_top x)⟩

theorem keep_open [Group.FG G] {p : ℕ} {e : G →* P α} {H : Subgroup G}
    (ho : OpenAt p e H) :
    ∃ S : Finset α, OpenAt p ((induced (cut S)).comp e) H := by
  obtain ⟨B,hB,hfin,hp,f,hf,hl⟩ := ho
  obtain ⟨n,hn⟩ := hf
  obtain ⟨S,hS⟩ := uniform e n
  refine ⟨S,B,hB,hfin,hp,f.comp (induced (put S)),FiniteLevel.induced ⟨n,hn⟩ _,?_⟩
  intro x hx
  apply hl
  exact (FiniteLevel.factors hn _ _ (hS x)).symm.trans (MonoidHom.mem_ker.mp hx)

theorem pullback_open {β : Type u} {f : FreeGroup α →* FreeGroup β} {e : G →* P α}
    {H : Subgroup G} {p : ℕ} (h : OpenAt p ((induced f).comp e) H) : OpenAt p e H := by
  obtain ⟨Q,hQ,hfin,hp,q,hq,hl⟩ := h
  exact ⟨Q,hQ,hfin,hp,q.comp (induced f),hq.induced f,hl⟩

end Parafree.Pro.Homology.Retraction
