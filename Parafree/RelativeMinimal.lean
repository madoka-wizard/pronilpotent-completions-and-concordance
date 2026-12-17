module

public import Parafree.RelativeMove
import Lean.Elab.Tactic.Omega

/-!
# A minimal number of extra generators and its persistence
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

variable {α : G ≃* G} {Y B : Finset G}

variable {D₀ : Subgroup G} {n : ℕ}

theorem step_fg (α : G ≃* G) (hu : U.FG) : (step α U).FG := by
  refine hu.sup ?_
  obtain ⟨S,hS,hf⟩ := (Subgroup.fg_iff _).mp hu
  refine (Subgroup.fg_iff _).mpr ⟨α.toMonoidHom '' S,?_,hf.image _⟩
  rw [← hS,MonoidHom.map_closure]

def Optimum (α : G ≃* G) (D₀ : Subgroup G) (n : ℕ) : Prop :=
  ∀ U : Subgroup G, U.FG → D₀ ≤ U → RelativeMin U (step α U) n

theorem optimum (α : G ≃* G) (hD : D₀.FG) :
    ∃ (U : Subgroup G) (Y : Finset G), U.FG ∧ D₀ ≤ U ∧
      Generates U (step α U) Y ∧ Optimum α D₀ Y.card := by
  classical
  have hex : ∃ n, ∃ (U : Subgroup G) (Y : Finset G), U.FG ∧ D₀ ≤ U ∧
      Generates U (step α U) Y ∧ Y.card = n := by
    obtain ⟨S,hS⟩ := step_fg α hD
    refine ⟨S.card,D₀,S,hD,le_rfl,⟨le_step,?_,?_⟩,rfl⟩
    · rw [← hS];exact Subgroup.subset_closure
    intro W _ hw
    rw [← hS];exact (Subgroup.closure_le _).mpr hw
  obtain ⟨U,Y,hU,h,hy,he⟩ := Nat.find_spec hex
  refine ⟨U,Y,hU,h,hy,?_⟩
  intro V hv hV B hb
  rw [he]
  exact Nat.find_min' hex ⟨V,B,hv,hV,hb,rfl⟩

theorem shifted_generates (h : Generates U (step α U) S) :
    Generates (step α U) (step α (step α U)) (α '' S) := by
  refine ⟨le_step,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact step_in _ (h.mem ht)
  intro Z hZ hs
  have hu : step α U ≤ Z.comap α.toMonoidHom :=
    h.least (fun _ hx => hZ (step_in _ hx)) (fun _ hx => hs ⟨_,hx,rfl⟩)
  exact step_le hZ (fun _ hx => hu hx)

theorem prefix_extensions (h : Generates U W {x}) (b : Generates W (step α U) B)
    (hu : U.FG) (hd : D₀ ≤ U) (hm : Optimum α D₀ n) (hb : B.card < n) :
    ∃ Y : Finset G, (Y : Set G) = insert (α x) (B : Set G) ∧
      Y.card = n ∧ Generates W (step α W) Y ∧ α x ∉ step α U := by
  classical
  let Y := insert (α x) B
  have he : (Y : Set G) = insert (α x) (B : Set G) := Finset.coe_insert _ _
  have hW : W.FG := by
    rw [← h.closure,Subgroup.closure_union,Subgroup.closure_eq]
    exact hu.sup ((Subgroup.fg_iff _).mpr ⟨{x},rfl,Set.finite_singleton _⟩)
  have hlo := hm W hW (hd.trans h.le)
  have hg : Generates W (step α W) Y := he.symm ▸ step_move h b
  have hn := hlo _ hg
  have he' : Y.card ≤ B.card + 1 := Finset.card_insert_le _ _
  refine ⟨Y,he,by omega,hg,fun hx => (Nat.not_le_of_lt hb) (hlo B ?_)⟩
  exact ⟨le_step,fun _ ht => step_mono h.le (b.mem ht),fun hZ hB =>
    hg.least hZ (by rw [he];exact Set.insert_subset (b.least hZ hB hx) hB)⟩

end Parafree.Coherence
