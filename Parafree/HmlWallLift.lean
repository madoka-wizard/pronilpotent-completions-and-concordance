module

public import Parafree.HmlWallCharacters

/-!
# Transport across a solid torus with trivial meridional holonomy
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised Orr

namespace CircleLink

open Handle Slicing

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    {o : X} {f : X → X → G} {q : FundamentalGroup X o →* G}

def read (b : C(Y,X)) (x : Y) (r : Path (b x) o) :=
  (shift r).toMonoidHom.comp (FundamentalGroup.map b x)

theorem compare_weights (hf : Flat univ f) (hq : ∀ p : Path o o, Travels f p (q (cls p))⁻¹)
    (b : C(Y,X)) (x : Y) (r : Path (b x) o) (p t : Path x x)
    (he : q (read b x r (cls p)) = q (read b x r (cls t))) :
    hf.weight (p.map b.continuous) = hf.weight (t.map b.continuous) := by
  have hw (u : Path x x) : (q (read b x r (cls u)))⁻¹ =
      (hf.weight r)⁻¹ * (hf.weight (u.map b.continuous) * hf.weight r) := by
    change (q (shift r (cls (u.map b.continuous))))⁻¹ = _
    rw [shift_loop,← hf.back,← Flat.join,← Flat.join]
    exact (hq _).unique (hf.follows _)
  apply mul_right_cancel (b := hf.weight r)
  apply mul_left_cancel (a := (hf.weight r)⁻¹)
  rw [← hw,← hw,he]

theorem solid (hf : Flat univ f) (hq : ∀ p : Path o o, Travels f p (q (cls p))⁻¹)
    (b : C(Torus,X)) (x : Torus) (r : Path (b x) o)
    (h : q (read b x r (around x)) = 1) :
    ∃ g a, Flat univ g ∧ Gauge univ (fun y z : Torus => g (Attachment.side y)
      (Attachment.side z)) (fun y z => f (b y) (b z)) a := by
  have := loop_connected
  have := path_circle
  let d : C(MeridianCircle × D2,X) :=
    b.comp ⟨fun y => (y.1,x.2),continuous_fst.prodMk continuous_const⟩
  let k : C(Torus,Torus) := ⟨fun y => (y.1,x.2),continuous_fst.prodMk continuous_const⟩
  have hg := hf.pull d d.continuous (fun _ => mem_univ _)
  have hh := hf.pull b b.continuous (fun _ => mem_univ _)
  have hw := hh.pull k k.continuous (fun _ => mem_univ _)
  have hp (p : Path x x) : hw.weight p = hh.weight p := by
    have he := same_longitude x (q.comp (read b x r)) h
      (cls (p.map k.continuous)) (cls p) rfl
    have ha := compare_weights hf hq b x r (p.map k.continuous) p he
    have hw' : Travels f ((p.map k.continuous).map b.continuous) (hw.weight p) := hw.follows p
    have hh' : Travels f (p.map b.continuous) (hh.weight p) := hh.follows p
    exact (hw'.unique (hf.follows _)).trans (ha.trans ((hf.follows _).unique hh'))
  obtain ⟨a,_,ha⟩ := hw.gauge_of_loops hh (circle_basis.prod loop_basis).charts x hp
  exact ⟨_,a,hg,ha⟩

end CircleLink

end Parafree.Pro.Homology.Transport

end

