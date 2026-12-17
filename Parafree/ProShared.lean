module

public import Parafree.ProJointFacts
public import Parafree.FiniteCross
import Lean.Elab.Tactic.Omega

/-!
# One compatible coefficient division ring in each positive characteristic
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u

open Fractions Filter

variable {α G : Type u} [Group G] {p : ℕ}

/-- The properties of the common skew field that are used in the proof. -/
structure Compatible (e : G →* P α) (M : Model G p) : Prop where
  prime : p.Prime
  injective : Function.Injective e
  ind : ∀ U, OpenAt p e U → Independent M.act U
  sep : ∀ x y, ¬ Commute x y → Detects M.act x y

variable {e : G →* P α} {M : Model G p}

theorem finite_model [Group.FG G] (he : Function.Injective e) (hp : p.Prime) :
    ∃ M : Model G p, Compatible e M := by
  obtain ⟨T,_,hc,hf⟩ := Tower_data he hp
  let L := T.canonical hp
  refine ⟨T.limitModel hp L,hp,he,?_,fun _ _ h => tower_detects he T hp hc hf L h⟩
  intro U hu
  obtain ⟨i,hi⟩ := hf _ hu
  exact T.independent hp L ((T.le i).trans hi)

theorem shared_model (he : Function.Injective e) (hp : p.Prime) :
    ∃ M : Model G p, Compatible e M := by
  let _ : ∀ i : Finset G, Group.FG (localGroup i) := localFG
  choose M hM using fun i : Finset G =>
    finite_model (e := e.comp (localGroup i).subtype) (he.comp (localGroup i).subtype_injective) hp
  let L : ProductLimit M := Classical.choice (joint_exists _)
  refine ⟨jointModel M L,hp,he,?_,fun _ _ h => joint_detects M L h (fun i => (hM i).sep)⟩
  intro U hu
  exact joint_independent M L (Eventually.of_forall fun i => (hM i).ind _ (hu.sub _))

theorem common_field (α : Type u) (hp : p.Prime) :
    ∃ M : Model (P α) p, Compatible (MonoidHom.id _) M :=
  shared_model Function.injective_id hp

variable {J : Type u} [Group J]

def restrictModel (M : Model G p) (f : J →* G) (hf : Function.Injective f) : Model J p :=
  ⟨M.D,M.ρ.comp (push p f),M.faithful.comp (push_inj _ hf)⟩

theorem restrict_act (M : Model G p) (f : J →* G) (hf : Function.Injective f) :
    (restrictModel M f hf).act = M.act.comp f := by
  ext g
  change M.ρ (push p f (regular _ _ g)) = M.ρ (regular _ _ (f g))
  rw [push_reg]

theorem Compatible.restrict (h : Compatible e M) (f : J →* G) (hf : Function.Injective f) :
    Compatible (e.comp f) (restrictModel M f hf) := by
  refine ⟨h.prime,h.injective.comp hf,?_,?_⟩
  · intro U hu
    obtain ⟨V,hV,rfl⟩ := hu.ambient
    rw [restrict_act]
    change Independent (M.act.comp f) ((V.comap e).comap f)
    have hv : OpenAt p e (V.comap e) := hV.comap e
    exact independent_comap f (h.ind (V.comap e) hv)
  intro x y hn
  have hn' : ¬ Commute (f x) (f y) := fun he => hn (hf
    (by rw [map_mul,map_mul,he.eq]))
  obtain ⟨d,hd,he⟩ := h.sep _ _ hn'
  rw [restrict_act]
  change Detects (M.act.comp f) x y
  refine ⟨fun g => d (f g),?_,he⟩
  intro g k
  dsimp only
  rw [map_mul,hd]
  rfl

theorem Compatible.system [Group.FG G] (h : Compatible e M) :
    ∃ T : Tower G, System T M ∧ (∀ i, OpenAt p e (T.H i)) :=
  system_of_open h.injective h.prime h.ind

theorem Compatible.family [Group.FG G] (h : Compatible e M) :
    Nonempty (Family M.act) := finite_family _ h.sep

end Parafree.Pro
