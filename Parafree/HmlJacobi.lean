module

public import Parafree.ProSuccessive
import Lean.Elab.Tactic.Omega

/-!
# An even iterated bracket can be compensated in the last central layer
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology

open scoped commutatorElement

universe u

variable {G : Type u} [Group G] {i j n : ℕ}

theorem depth_bracket {x y : G} (hx : x ∈ lowerCentral G i) (hy : y ∈ lowerCentral G j) :
    ⁅x,y⁆ ∈ lowerCentral G (i+j+1) :=
  Magnus.lowerCentral_comm G i j (Subgroup.commutator_mem_commutator hx hy)

theorem depth_left (b : G) {x : G} (hx : x ∈ lowerCentral G i) :
    ⁅b,x⁆ ∈ lowerCentral G (i+1) := by
  simpa only [zero_add] using depth_bracket (i := 0) (Subgroup.mem_top b) hx

theorem deep_commute (hn : lowerCentral G n = ⊥) {x y : G}
    (hx : x ∈ lowerCentral G i) (hy : y ∈ lowerCentral G j) (h : n ≤ i+j+1) :
    Commute x y := by
  have ha := Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) h (depth_bracket hx hy)
  change ⁅x,y⁆ ∈ lowerCentral G n at ha
  rw [hn,Subgroup.mem_bot] at ha
  exact commutatorElement_eq_one_iff_mul_comm.mp ha

/-- Apply conjugation to a bracket in the penultimate layer. -/
theorem last_derivation (hn : lowerCentral G (n+2) = ⊥) (b : G) {x y : G}
    (hx : x ∈ lowerCentral G i) (hy : y ∈ lowerCentral G j) (h : i+j+1 = n) :
    ⁅b,⁅x,y⁆⁆ = ⁅x,⁅b,y⁆⁆ * ⁅⁅b,x⁆,y⁆ := by
  have ha := depth_left b hx
  have hb := depth_left b hy
  have hc := depth_bracket hx hy
  have hd : ⁅⁅b,x⁆,y⁆ ∈ lowerCentral G (n+1) := by
    rw [show n+1 = (i+1)+j+1 by omega]
    exact depth_bracket ha hy
  have he : ⁅x,⁅b,y⁆⁆ ∈ lowerCentral G (n+1) := by
    rw [show n+1 = i+(j+1)+1 by omega]
    exact depth_bracket hx hb
  have hm := deep_commute hn ha hb (by omega)
  have h₁ := deep_commute hn ha hc (by omega)
  have h₂ := deep_commute hn hb hc (by omega)
  have h₃ := central_last hn hd ⁅b,y⁆
  have h₄ := central_last hn he ⁅b,x⁆
  have h₅ := central_last hn hd ⁅x,y⁆
  apply mul_right_cancel (b := ⁅x,y⁆)
  rw [← conj_eq_commutatorElement_mul,map_commutatorElement,
    conj_eq_commutatorElement_mul,conj_eq_commutatorElement_mul,commutator_snd,
    commutator_fst,commutator_fst,
    commutatorElement_eq_one_iff_mul_comm.mpr hm.eq,h₄.symm.eq,mul_inv_cancel_right,mul_one,
    h₁.eq,mul_inv_cancel_right,h₅.symm.eq,← mul_assoc ⁅b,y⁆,h₃.symm.eq,
    mul_assoc ⁅⁅b,x⁆,y⁆,h₂.eq]
  simp only [← mul_assoc,mul_inv_cancel_right]

def iterBracket (a b : G) : ℕ → G
  | 0 => a
  | i+1 => ⁅b, iterBracket a b i⁆

theorem iter_depth (a b : G) (i : ℕ) : iterBracket a b i ∈ lowerCentral G i := by
  induction i with
  | zero => exact Subgroup.mem_top _
  | succ i ih => exact depth_left _ ih

theorem iter_map {Q : Type*} [Group Q] (f : G →* Q) (a b : G) (i : ℕ) :
    f (iterBracket a b i) = iterBracket (f a) (f b) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterBracket,iterBracket,map_commutatorElement,ih]

theorem compensate_aux (hn : lowerCentral G (n+2) = ⊥) (a b : G)
    (d i : ℕ) (h : i+(i+2*d) = n) :
    ∃ z ∈ lowerCentral G n, ⁅iterBracket a b i,iterBracket a b (i+2*d)⁆ = ⁅b,z⁆ := by
  induction d generalizing i with
  | zero => exact ⟨1,Subgroup.one_mem _,by simp [commutatorElement_def]⟩
  | succ d ih =>
    let j := i+2*d+1
    let x := iterBracket a b i
    let y := iterBracket a b j
    have hij : i+j+1 = n := by unfold j; omega
    obtain ⟨z,hz,he⟩ := ih (i+1) (by omega)
    rw [show (i+1)+2*d = j by unfold j; omega] at he
    change ⁅⁅b,x⁆,y⁆ = ⁅b,z⁆ at he
    have hc : ⁅x,y⁆ ∈ lowerCentral G n := hij ▸ depth_bracket (iter_depth a b i) (iter_depth a b j)
    have h₁ := last_derivation hn b (iter_depth a b i) (iter_depth a b j) hij
    change ⁅b,⁅x,y⁆⁆ = ⁅x,⁅b,y⁆⁆ * ⁅⁅b,x⁆,y⁆ at h₁
    have h₂ (u v : G) (hv : v ∈ lowerCentral G n) : ⁅b,u*v⁆ = ⁅b,u⁆ * ⁅b,v⁆ := by
      rw [commutator_snd,(bracket_last hn hv b u).symm.eq,mul_inv_cancel_right]
    have h₃ : ⁅b,z⁆ * ⁅b,z⁻¹⁆ = 1 := by
      rw [← h₂ _ _ (Subgroup.inv_mem _ hz),mul_inv_cancel]
      simp [commutatorElement_def]
    refine ⟨⁅x,y⁆ * z⁻¹,Subgroup.mul_mem _ hc (Subgroup.inv_mem _ hz),?_⟩
    rw [show i+2*(d+1) = j+1 by unfold j; omega]
    change ⁅x,⁅b,y⁆⁆ = _
    rw [h₂ _ _ (Subgroup.inv_mem _ hz),h₁,he,mul_assoc,h₃,mul_one]

theorem compensate (hn : lowerCentral G (n+2) = ⊥) (a b : G) (h : 2 ∣ n) :
    ∃ z ∈ lowerCentral G n, ⁅a,iterBracket a b n⁆ * ⁅b,z⁆ = 1 := by
  obtain ⟨d,rfl⟩ := h
  obtain ⟨z,hz,he⟩ := compensate_aux hn a b d 0 (by omega)
  rw [zero_add] at he
  refine ⟨z⁻¹,Subgroup.inv_mem _ hz,?_⟩
  change ⁅iterBracket a b 0,_⁆ * _ = _
  have hl := commutator_snd b z z⁻¹
  rw [(bracket_last hn (Subgroup.inv_mem _ hz) b z).symm.eq,mul_inv_cancel_right] at hl
  rw [he,← hl]; simp [commutatorElement_def]

end Parafree.Pro.Homology
