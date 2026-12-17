module

public import Parafree.RelativeBasis
public import Parafree.InduceCross
import Lean.Elab.Tactic.Omega

/-!
# Reading a homomorphism on a distinguished fiber of an action
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

variable {Ω : Type w} {ρ : G → Equiv.Perm Ω} {o : D → Ω} {a b : D}

def Carries (ρ : G → Equiv.Perm Ω) (o : D → Ω) (g : G) (a : D) : Prop :=
  ∀ d : D, ρ g (o d) = o (a*d)

namespace Carries

omit [Group G] in
theorem unique (ho : Function.Injective o) (h : Carries ρ o x a) (k : Carries ρ o x b) :
    a = b := by
  simpa only [mul_one] using ho ((h 1).symm.trans (k 1))

theorem mul (hl : Law V ρ) (hx : x ∈ V) (hy : y ∈ V)
    (h : Carries ρ o x a) (k : Carries ρ o y b) : Carries ρ o (x*y) (a*b) := by
  intro d
  rw [hl _ hx _ hy,Equiv.Perm.mul_apply,k d,h _,mul_assoc]

theorem inv (hl : Law V ρ) (hx : x ∈ V) (h : Carries ρ o x a) :
    Carries ρ o x⁻¹ a⁻¹ := by
  intro d
  rw [hl.inv hx]
  apply (ρ x).injective
  rw [h _,mul_inv_cancel_left]
  exact (ρ x).apply_symm_apply _

def domain (hl : Law V ρ) (o : D → Ω) : Subgroup G where
  carrier := {g | g ∈ V ∧ ∃ a : D, Carries ρ o g a}
  one_mem' := ⟨V.one_mem,1,fun d => by rw [hl.one,one_mul];rfl⟩
  mul_mem' := by
    rintro x y ⟨hx,a,ha⟩ ⟨hy,b,hb⟩
    exact ⟨V.mul_mem hx hy,a*b,mul hl hx hy ha hb⟩
  inv_mem' := by
    rintro x ⟨hx,a,ha⟩
    exact ⟨V.inv_mem hx,a⁻¹,inv hl hx ha⟩

theorem recover (hl : Law V ρ) (ho : Function.Injective o) (hg : Generates U V S)
    (f z : G → D) (hu : ∀ t ∈ U, Carries ρ o t (f t))
    (hs : ∀ t ∈ S, Carries ρ o t (z t)) :
    ∃ k : G → D, Law V k ∧ (∀ t ∈ U, k t = f t) ∧ ∀ t ∈ S, k t = z t := by
  have he : V ≤ domain hl o := hg.least (fun _ hx => ⟨hg.le hx,_,hu _ hx⟩)
    (fun _ hx => ⟨hg.mem hx,_,hs _ hx⟩)
  have hc (g : G) : ∃ a : D, g ∈ V → Carries ρ o g a := by
    by_cases h : g ∈ V
    · obtain ⟨b,hb⟩ := (he h).2
      exact ⟨b,fun _ => hb⟩
    exact ⟨1,fun hh => False.elim (h hh)⟩
  choose k hk using hc
  refine ⟨k,?_,fun t ht => unique ho (hk _ (hg.le ht)) (hu _ ht),
    fun t ht => unique ho (hk _ (hg.mem ht)) (hs _ ht)⟩
  exact fun _ hx _ hy => unique ho (hk _ (V.mul_mem hx hy)) (mul hl hx hy (hk _ hx) (hk _ hy))

end Carries

open Dehn.Extension Fractions

theorem perm_extension {f : G → D} (h : Law U f) :
    ∃ ρ : G → Equiv.Perm ((G ⧸ U) × D), Law V ρ ∧
      ∀ t ∈ U, Carries ρ (fun d => (start U,d)) t (f t) := by
  let act (x : G) (p : (G ⧸ U) × D) := (x • p.1,h.hom (leg U x p.1) * p.2)
  have hm (x y : G) (p : (G ⧸ U) × D) : act (x*y) p = act x (act y p) := by
    simp only [act,mul_smul,leg_mul,map_mul,mul_assoc]
  have hu (p : (G ⧸ U) × D) : act 1 p = p := by
    have hh : leg U 1 p.1 = 1 := by apply Subtype.ext;simp [leg]
    simp [act,hh]
  let r (x : G) : Equiv.Perm ((G ⧸ U) × D) :=
    ⟨act x,act x⁻¹,fun p => by rw [← hm,inv_mul_cancel,hu],fun p => by rw [← hm,mul_inv_cancel,hu]⟩
  refine ⟨r,fun x _ y _ => Equiv.ext (hm x y),?_⟩
  intro t ht d
  let u : U := ⟨t,ht⟩
  change (u.val • start U,h.hom (leg U u.val (start U))*d) = _
  rw [start_fixed,leg_start]
  rfl

end Parafree.Coherence
