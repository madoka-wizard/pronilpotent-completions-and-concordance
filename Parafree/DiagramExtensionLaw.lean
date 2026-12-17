module

public import Parafree.DiagramTransport
import Lean.Elab.Tactic.Omega

/-!
# Extension of prescribed homomorphisms from tight diagrams
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable [IsFreeGroup G] {U V W : Subgroup G} {P : Finset G} {n : ℕ}

namespace Diagram

variable {A : Finset ℕ} {E : Finset (Edge G)} {e b : Edge G} {w : ℕ → G}


open scoped Classical

open Dehn.Extension

variable {D : Type v} [Group D] {f z : G → D} {a c : Node G} {d r : D}

variable {η : Edge G → D} {ρ : G →* Equiv.Perm (Space U D)}

theorem Pins.carries (hp : Pins U P) (hf : Law U f)
    (h : ∀ a ∈ P, Return (U := U) f ρ w (.inl a)) :
    ∀ x ∈ U, Carries ρ (marker U f (.inl 1)) x (f x) := by
  let o := marker U f (.inl 1)
  have hl : Law U ρ := fun x _ y _ => map_mul ρ x y
  let S : Subgroup G :=
    { carrier := {x | x ∈ U ∧ Carries ρ o x (f x)}
      one_mem' := ⟨U.one_mem,fun d => by rw [hf.one,one_mul,map_one];rfl⟩
      mul_mem' := by
        rintro x y ⟨hx,h₁⟩ ⟨hy,h₂⟩
        refine ⟨U.mul_mem hx hy,?_⟩
        rw [hf _ hx _ hy]
        exact Carries.mul hl hx hy h₁ h₂
      inv_mem' := by
        rintro x ⟨hx,h₁⟩
        refine ⟨U.inv_mem hx,?_⟩
        rw [hf.inv hx]
        exact Carries.inv hl hx h₁ }
  have hle : U ≤ S := hp.spans S fun p h₁ q h₂ h₃ =>
    ⟨h₃,pin_return hf (h _ h₁) (h _ h₂) h₃⟩
  exact fun _ hx => (hle hx).2

theorem Tight.extends_extras (ht : Tight U P E) (p : Minimal U V P n A E)
    (hp : Pins U P) {Z : Finset (Edge G)} (hg : Growing P V E A Z w) :
    Extends U V (extras E Z w) := by
  intro D _ f z hf
  let η (e : Edge G) : D := if e ∈ E \ Z then z (Edge.weight w e) else 1
  have hi (e : Edge G) (he : e.internal P) : η e = 1 :=
    if_neg fun h => p.external (Finset.mem_sdiff.mp h).1 he
  have hz (e : Edge G) (he : e ∈ Z) : η e = 1 :=
    if_neg fun h => (Finset.mem_sdiff.mp h).2 he
  obtain ⟨ρ,hρ⟩ := ht.realize hf hi
  have hret {a : Node G} (ha : ok P A a) := hρ.return_all hp.joined hg hi hz ha
  have hl : Law V ρ := fun x _ y _ => map_mul ρ x y
  have ho : Function.Injective (marker U f (.inl 1)) :=
    fun d r he => encode_injective _ _ _ (Sum.inl.inj he)
  refine Carries.recover hl ho (hg.generates p.toPresents) f z
    (hp.carries (w := w) hf (fun a ha => hret ha)) ?_
  intro x hx
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
  have hmem := (Finset.mem_sdiff.mp he).1
  have h := hρ.read hmem (hret (p.ends e hmem true)) (hret (p.ends e hmem false))
  rwa [show η e = z (Edge.weight w e) from if_pos he] at h

theorem alternative (hr : ResiduallyP G 2) (hp : Pins U P) [Group.FG V]
    {Y : Finset G} (hy : Generates U V Y) (hm : RelativeMin U V Y.card) :
    Extends U V Y ∨ Decrease U V P Y.card := by
  obtain ⟨A,E,p⟩ := minimal_exists hp.one hy
  by_cases ht : Tight U P E
  · obtain ⟨Z,w,h⟩ := p.toPresents.forest
    have hg := h.generates p.toPresents
    have h₁ := hm _ hg
    have h₂ := h.count
    have h₃ := p.bound
    exact Or.inl (exchange hr hg hy (by omega) (ht.extends_extras p hp h))
  exact Or.inr (p.decrease ht)

end Diagram

end Parafree.Coherence
