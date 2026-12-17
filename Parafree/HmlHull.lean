module

public import Parafree.HmlLevine
public import Parafree.HmlFGStages
import Lean.Elab.Tactic.Omega

/-!
# Subgroups closed under solutions, and the least such subgroup
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Revised

open Acyclic

variable {G B D : Type} [Group G] [Group B] [Group D] {t : Theory}

def Stable (t : Theory) (H : Subgroup B) : Prop :=
  ∀ {C I : Type} [Finite I] (c : C → B), (∀ a, c a ∈ H) →
    ∀ (w : I → Word C I), Admissible t w → ∀ x : I → B, Solves c w x → ∀ i, x i ∈ H

theorem Stable.closed {H : Subgroup B} (h : Stable t H) (ac : Closed t B) : Closed t H := by
  intro C I _ c w hw
  obtain ⟨x,hx,hu⟩ := ac (H.subtype ∘ c) w hw
  let y : I → H := fun i => ⟨x i,h _ (fun a => (c a).property) w hw x hx i⟩
  refine ⟨y,fun i => H.subtype_injective ?_,fun z hz => funext fun i => H.subtype_injective ?_⟩
  · rw [eval_map]
    exact hx i
  · exact congrFun (hu _ (hz.map H.subtype)) i

theorem stable_range (ac : Closed t B) (ad : Closed t D) (p : D →* B) :
    Stable t p.range := by
  intro C I _ c hc w hw x hx i
  choose d hd using (show ∀ a, ∃ y, p y = c a from hc)
  obtain ⟨y,hy,_⟩ := ad d w hw
  have he := hy.map p
  rw [show p ∘ d = c from funext hd] at he
  exact ⟨y i,congrFun ((ac c w hw).unique he hx) i⟩

theorem closed_prod (ac : Closed t B) (ad : Closed t D) : Closed t (B × D) := by
  intro C I _ c w hw
  let p := MonoidHom.fst B D
  let q := MonoidHom.snd B D
  obtain ⟨x,hx,hux⟩ := ac (p ∘ c) w hw
  obtain ⟨y,hy,huy⟩ := ad (q ∘ c) w hw
  let z := fun i => (x i,y i)
  refine ⟨z,fun i => Prod.ext ?_ ?_,fun u hu => funext fun i => Prod.ext ?_ ?_⟩
  · exact (hx i).trans (eval_map p c z (w i)).symm
  · exact (hy i).trans (eval_map q c z (w i)).symm
  · exact congrFun (hux _ (hu.map p)) i
  · exact congrFun (huy _ (hu.map q)) i

theorem stages_stable [Group.FG G] (j : G →* B) : Stable t (LocalStages.family j) := by
  intro C I _ c hc w hw x hx
  exact LocalStages.stable (fun a => ⟨c a,hc a⟩) hw.balanced hx

def hull (t : Theory) (j : G →* B) :=
  sInf {H : Subgroup B | (∀ a, j a ∈ H) ∧ Stable t H}

theorem mem_hull (t : Theory) (j : G →* B) (a : G) : j a ∈ hull t j :=
  Subgroup.mem_sInf.mpr fun _ h => h.1 a

theorem hull_le {j : G →* B} {H : Subgroup B} (hc : ∀ a, j a ∈ H) (h : Stable t H) :
    hull t j ≤ H := sInf_le (show (∀ a, j a ∈ H) ∧ Stable t H from ⟨hc,h⟩)

theorem hull_stable (t : Theory) (j : G →* B) : Stable t (hull t j) := by
  intro C I _ c hc w hw x hx i
  apply Subgroup.mem_sInf.mpr
  intro H h
  exact h.2 c (fun a => Subgroup.mem_sInf.mp (hc a) _ h) w hw x hx i

def hullUnit (t : Theory) (j : G →* B) := j.codRestrict (hull t j) (mem_hull t j)

theorem hull_ext {j : G →* B} (ac : Closed t D) {u v : hull t j →* D}
    (huv : u.comp (hullUnit t j) = v.comp (hullUnit t j)) : u = v := by
  let H := hull t j
  let L := (u.eqLocus v).map H.subtype
  have hc : ∀ a, j a ∈ L := fun a => ⟨hullUnit t j a,DFunLike.congr_fun huv a,rfl⟩
  have hs : Stable t L := by
    intro C I _ c h w hw x hx i
    choose d hd he using (show ∀ a, ∃ y ∈ u.eqLocus v, H.subtype y = c a from h)
    have h' : ∀ a, c a ∈ H := fun a => he a ▸ (d a).property
    let y : I → H := fun k => ⟨x k,hull_stable t j c h' w hw x hx k⟩
    have hy : Solves d w y := by
      intro k
      apply H.subtype_injective
      rw [eval_map,show H.subtype ∘ d = c from funext he]
      exact hx k
    have heq : u ∘ d = v ∘ d := funext hd
    have hu := hy.map u
    rw [heq] at hu
    exact ⟨y i,congrFun ((ac (v ∘ d) w hw).unique hu (hy.map v)) i,rfl⟩
  apply MonoidHom.ext
  intro x
  obtain ⟨y,hy,he⟩ := hull_le hc hs x.property
  obtain rfl : y = x := Subtype.ext he
  exact hy

end Parafree.Pro.Homology.Revised
