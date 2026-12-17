module

public import Parafree.DiagramTight
public import Parafree.PartialMirror
import Lean.Elab.Tactic.Omega

/-!
# Coordinates on fibers of pinned and auxiliary vertices
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable [IsFreeGroup G] {U V W : Subgroup G} {P : Finset G} {n : ℕ}

namespace Diagram

variable {A : Finset ℕ} {E : Finset (Edge G)} {e b : Edge G} {w : ℕ → G}


open scoped Classical

open Dehn.Extension

variable {D : Type v} [Group D] {f z : G → D} {a c : Node G} {d r : D}

abbrev Sheet (U : Subgroup G) (D : Type v) := ((G ⧸ U) ⊕ ℕ) × D
abbrev Space (U : Subgroup G) (D : Type v) := Sheet U D ⊕ Sheet U D

def phase (U : Subgroup G) (f : G → D) : Node G → D
  | .inl p => (f (p * repr U (QuotientGroup.mk p⁻¹)))⁻¹
  | .inr _ => 1

def encode (U : Subgroup G) (f : G → D) (a : Node G) (d : D) : Sheet U D :=
  (key U a,phase U f a * d)

omit [IsFreeGroup G] in
theorem encode_injective (U : Subgroup G) (f : G → D) (a : Node G) :
    Function.Injective (encode U f a) := by
  intro d d' h
  exact mul_left_cancel (show phase U f a * d = phase U f a * d' from congrArg Prod.snd h)

omit [IsFreeGroup G] in
theorem enc_key (h : encode U f a d = encode U f c r) : key U a = key U c :=
  congrArg Prod.fst h

omit [IsFreeGroup G] in
theorem rel_phase (hf : Law U f) {p q : G} (h : p * q⁻¹ ∈ U) :
    phase U f (.inl p) * f (p*q⁻¹) = phase U f (.inl q) := by
  have he : (QuotientGroup.mk p⁻¹ : G ⧸ U) = QuotientGroup.mk q⁻¹ :=
    Sum.inl.inj (key_eq.mpr h)
  let t := repr U (QuotientGroup.mk q⁻¹)
  have ht : q*t ∈ U := by
    have hh := QuotientGroup.eq.mp (mk_repr U (QuotientGroup.mk q⁻¹)).symm
    rw [inv_inv] at hh
    exact hh
  have hh := hf _ h _ ht
  rw [mul_assoc,inv_mul_cancel_left] at hh
  rw [phase,phase,he]
  change (f (p*t))⁻¹ * f (p*q⁻¹) = (f (q*t))⁻¹
  rw [hh,mul_inv_rev,inv_mul_cancel_right]

theorem encode_change (hf : Law U f) {p q : G} (h : p*q⁻¹ ∈ U) (d : D) :
    encode U f (.inl p) (f (p*q⁻¹) * d) = encode U f (.inl q) d := by
  rw [encode,encode,key_eq.mpr h,← mul_assoc,rel_phase hf h]

theorem encode_same (hf : Law U f) {p q : G}
    (h : encode U f (.inl p) d = encode U f (.inl q) r) :
    d = f (p*q⁻¹) * r :=
  encode_injective U f (.inl p) (h.trans (encode_change hf (key_eq.mp (enc_key h)) _).symm)

theorem internal_equal (hf : Law U f) (he : e.internal P) (hb : b.internal P)
    (ht : e.tag = b.tag) (s : Bool)
    (h : encode U f (e.pt s) d = encode U f (b.pt s) r) :
    encode U f (e.pt (!s)) d = encode U f (b.pt (!s)) r := by
  obtain ⟨p,_,q,_,hp,hq,he'⟩ := he
  obtain ⟨a,_,c,_,ha,hc,hb'⟩ := hb
  have hid : q*c⁻¹ = p*a⁻¹ := by
    rw [← he',← hb',ht,mul_inv_rev,mul_assoc,mul_inv_cancel_left]
  cases s
  · rw [hq,hc] at h
    have hk := key_eq.mp (enc_key h)
    have hd := encode_same hf h
    rw [hid] at hk hd
    change encode U f (e.pt true) d = encode U f (b.pt true) r
    rw [hp,ha,hd,encode_change hf hk]
  rw [hp,ha] at h
  have hk := key_eq.mp (enc_key h)
  have hd := encode_same hf h
  rw [← hid] at hk hd
  change encode U f (e.pt false) d = encode U f (b.pt false) r
  rw [hq,hc,hd,encode_change hf hk]

end Diagram

end Parafree.Coherence
