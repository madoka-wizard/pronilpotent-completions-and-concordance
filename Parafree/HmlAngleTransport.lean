module

public import Parafree.HmlRoundConcordance

/-!
# Extending abelian characters across a cylinder and evaluating them on collars
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X A : Type} [TopologicalSpace X] [CommGroup A] {U V B S : Set X}
    {f : X → X → A}

theorem Cylinder.character (c : Cylinder U V B) (s : Short ↥(B ∩ U))
    {o : ↥(B ∩ U)} (χ : FundamentalGroup ↥(B ∩ U) o →* A) :
    ∃ f, Flat U f ∧ Represents (B ∩ U) o χ f := by
  obtain ⟨v,hv⟩ := s.rep o χ
  let p : A →* Unit := 1
  have hp : Function.Surjective p := fun _ => ⟨1,Subsingleton.elim _ _⟩
  have hc : p.ker ≤ Subgroup.center A := fun _ _ =>
    Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _
  obtain ⟨w,hw,_,he⟩ := c.lift p hp hc (Flat.one U) hv.flat
    (fun _ _ => ⟨univ,univ_mem,fun _ _ _ _ => Subsingleton.elim _ _⟩)
  exact ⟨w,hw,hv.congr (hw.mono inter_subset_right) he⟩

theorem Annulus.weight {x y : X} {p : Path x x} {q : Path y y}
    (h : Annulus p q) (hf : Flat univ f) : hf.weight p = hf.weight q := by
  obtain ⟨r,hr⟩ := h.square
  have he := ((hf.follows _).homotopy hf hr).unique (hf.follows _)
  rw [Flat.join,Flat.join,mul_comm (hf.weight r)] at he
  exact mul_right_cancel he

theorem Represents.based_value {o z : S} {φ : FundamentalGroup ↥S o →* A}
    (h : Represents S o φ f) (r : Path o z) (b : FundamentalGroup ↥S o)
    (p : Path z z) (hp : FundamentalGroup.fundamentalGroupMulEquivOfPath r b = cls p) :
    Travels f (fun t => (p t).val) (φ b)⁻¹ := by
  obtain ⟨ψ,hψ⟩ := h.flat.represents z
  have he := hψ.abelian h (i := Subset.rfl) r b
  have hh : based Subset.rfl o r b = cls p := by
    obtain ⟨q,rfl⟩ := cls_surj b
    exact hp
  rw [hh] at he
  rw [← he]
  exact hψ.value p

variable {Y F : Type} [TopologicalSpace Y] [TopologicalSpace F]
    {W Z : Set (I × Y)} {v : I × Y → I × Y → A}

theorem Tube.characters (T : Tube W Z F) (hv : Flat W v)
    {a : ↥(face Y 0 ∩ W)} {b : ↥(face Y 1 ∩ W)}
    {φ : FundamentalGroup _ a →* A} {ψ : FundamentalGroup _ b →* A}
    (h : Represents _ a φ v) (k : Represents _ b ψ v)
    {x : F} (r : Path a (T.low x)) (s : Path b (T.high x))
    (u : FundamentalGroup _ a) (w : FundamentalGroup _ b)
    (g : FundamentalGroup F x)
    (hu : FundamentalGroup.fundamentalGroupMulEquivOfPath r u = FundamentalGroup.map T.low x g)
    (hw : FundamentalGroup.fundamentalGroupMulEquivOfPath s w = FundamentalGroup.map T.high x g) :
    φ u = ψ w := by
  obtain ⟨p,rfl⟩ := cls_surj g
  have h₁ := h.based_value r u (p.map T.low.continuous) hu
  have h₂ := k.based_value s w (p.map T.high.continuous) hw
  have he := (T.annulus p).weight hv.restrict
  have ha := hv.restrict.follows
    ((p.map T.low.continuous).map (endMap (face Y 0) W).continuous)
  have hb := hv.restrict.follows
    ((p.map T.high.continuous).map (endMap (face Y 1) W).continuous)
  exact inv_injective ((ha.unique h₁).symm.trans (he.trans (hb.unique h₂)))

end Parafree.Pro.Homology.Transport

end

