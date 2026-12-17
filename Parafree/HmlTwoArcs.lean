module

public import Parafree.HmlMarkedConcordance

/-!
# A loop formed by two arcs detects all holonomies
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X G : Type} [TopologicalSpace X] [Group G] {U V : Set X}
    {f g : X → X → G} {a b : X → G} {x y : X}

theorem Gauge.weight (h : Gauge U f g a) (hf : Flat univ f) (hg : Flat univ g)
    {p : Path x y} (hp : ∀ t, p t ∈ U) :
    hf.weight p = (a x)⁻¹ * hg.weight p * a y := by
  have he := h.travel p.continuous hp (hg.follows p)
  rw [p.source,p.target] at he
  exact (hf.follows p).unique he

structure Arcs (X : Type) [TopologicalSpace X] where
  U : Set X
  V : Set X
  closed : IsClosed U
  cover (x : X) : U ∈ 𝓝 x ∨ V ∈ 𝓝 x
  cu : IsPathConnected U
  cv : IsPathConnected V
  lu : Charts ↥U
  lv : Charts ↥V
  lc : Charts X
  su : TrivialPi ↥U
  sv : TrivialPi ↥V
  sides : Parts (U ∩ V) Bool
  cs (i : Bool) : IsPathConnected (sides.part i)
  o : X
  r : X
  first : o ∈ sides.part false
  second : r ∈ sides.part true

namespace Arcs

variable (A : Arcs X)

theorem left : A.o ∈ A.U ∩ A.V := A.sides.sub false A.first
theorem right : A.r ∈ A.U ∩ A.V := A.sides.sub true A.second

def p := (A.cu.joinedIn _ A.left.1 _ A.right.1).somePath
def q := (A.cv.joinedIn _ A.left.2 _ A.right.2).somePath
def loop : Path A.o A.o := A.p.trans A.q.symm

include A in
theorem connected : PathConnectedSpace X := by
  have hu : A.U ∪ A.V = univ := eq_univ_of_forall fun x =>
    (A.cover x).imp mem_of_mem_nhds mem_of_mem_nhds
  exact pathConnectedSpace_iff_univ.mpr (hu ▸ A.cu.union A.cv ⟨_,A.left⟩)

/-- Equality on the chosen loop forces equality of all based transports. -/
theorem detect (hf : Flat univ f) (hg : Flat univ g)
    (h : hf.weight A.loop = hg.weight A.loop) (w : Path A.o A.o) :
    hf.weight w = hg.weight w := by
  obtain ⟨a,ha,ha'⟩ := (hf.mono (subset_univ A.U)).compare_simple (hg.mono (subset_univ _))
    A.cu A.lu ⟨A.o,A.left.1⟩ (fun p => Path.Homotopic.Quotient.eq.mp
      ((A.su _).elim (cls p) (cls (Path.refl _))))
  obtain ⟨b,hb,hb'⟩ := (hf.mono (subset_univ A.V)).compare_simple (hg.mono (subset_univ _))
    A.cv A.lv ⟨A.o,A.left.2⟩ (fun p => Path.Homotopic.Quotient.eq.mp
      ((A.sv _).elim (cls p) (cls (Path.refl _))))
  change a A.o = 1 at ha
  change b A.o = 1 at hb
  have hp : ∀ t, A.p t ∈ A.U := (A.cu.joinedIn _ A.left.1 _ A.right.1).somePath_mem
  have hq : ∀ t, A.q t ∈ A.V := (A.cv.joinedIn _ A.left.2 _ A.right.2).somePath_mem
  have hr : a A.r = b A.r := by
    unfold loop at h
    rw [Flat.join,Flat.join,Flat.back,Flat.back,ha'.weight hf hg hp,hb'.weight hf hg hq,
      ha,hb,inv_one,one_mul,one_mul,mul_inv_rev,mul_assoc,← mul_assoc (a A.r)] at h
    exact mul_inv_eq_one.mp (mul_right_cancel ((mul_left_cancel h).trans (one_mul _).symm))
  have he (i : Bool) : EqOn a b (A.sides.part i) := by
    have hu := A.sides.sub i
    apply Gauge.unique (hg.mono (subset_univ _)) (A.cs i)
      (Near.mono ha' (hu.trans inter_subset_left)) (Near.mono hb' (hu.trans inter_subset_right))
      (x := if i then A.r else A.o)
    · cases i
      · exact A.first
      exact A.second
    cases i
    · exact ha.trans hb.symm
    exact hr
  classical
  let c (x : X) := if x ∈ A.U then a x else b x
  have hu : EqOn a c A.U := fun _ hx => (if_pos hx).symm
  have hv : EqOn b c A.V := by
    intro x hx
    unfold c
    split
    · next hy =>
      obtain ⟨i,hi⟩ := A.sides.cover _ ⟨hy,hx⟩
      exact (he i hi).symm
    rfl
  have hc : Gauge univ f g c := Near.glue A.cover (ha'.change hu) (hb'.change hv)
  rw [hc.weight hf hg (p := w) (fun _ => mem_univ _),← hu A.left.1,ha,inv_one,one_mul,mul_one]

end Arcs

end Parafree.Pro.Homology.Transport

end

