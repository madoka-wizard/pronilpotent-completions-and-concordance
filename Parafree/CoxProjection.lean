module

public import Parafree.CoxLayer
import Lean.Elab.Tactic.Omega

/-!
# An oriented wall with a chosen edge
-/

@[expose] public section

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)


structure Door where
  src : R.Cox
  tag : S

variable {R}

namespace Door

variable (L : R.Door)

def dst := L.src * R.gen L.tag
def rev : R.Door := ⟨L.dst,L.tag⟩
def fence := R.wall L.src L.tag
def room := R.residue L.src (R.star L.tag)
def pre (x : R.Cox) := R.side x L.fence = R.side L.src L.fence
def post (x : R.Cox) := R.side x L.fence = R.side L.dst L.fence

@[simp] theorem rev_src : L.rev.src = L.dst := rfl
@[simp] theorem rev_tag : L.rev.tag = L.tag := rfl
@[simp] theorem rev_dst : L.rev.dst = L.src := by
  change L.src * R.gen L.tag * R.gen L.tag = L.src
  rw [mul_assoc,R.gen_mul,mul_one]

@[simp] theorem rev_rev : L.rev.rev = L := by
  rw [rev,L.rev_dst,L.rev_tag]

@[simp] theorem rev_fence : L.rev.fence = L.fence := R.wall_back _ _

@[simp] theorem fence_lab : L.fence.lab = L.tag := rfl

theorem mem_room (x : R.Cox) : x ∈ L.room ↔ R.wall x L.tag = L.fence := by
  rw [room,mem_residue,← R.wall_eq,eq_comm]
  rfl

@[simp] theorem rev_room : L.rev.room = L.room := by
  ext x
  rw [mem_room,mem_room,rev_fence,rev_tag]

@[simp] theorem rev_pre (x : R.Cox) : L.rev.pre x ↔ L.post x := by
  rw [pre,post,rev_fence,rev_src]

@[simp] theorem rev_post (x : R.Cox) : L.rev.post x ↔ L.pre x := by
  rw [pre,post,rev_fence,rev_dst]

theorem solid : R.Solid L.room := solid_residue _ _
theorem src_mem : L.src ∈ L.room := residue_self _ _
theorem dst_mem : L.dst ∈ L.room := (L.mem_room _).mpr (R.wall_back _ _)
theorem gate (x : R.Cox) : ∃ p, R.Gate L.room x p := L.solid.gate ⟨_,L.src_mem⟩ x
theorem hit : L.fence ∈ R.cuts L.src L.dst := cuts_incident _ _

theorem either (x : R.Cox) : L.pre x ∨ L.post x :=
  or_iff_not_imp_left.mpr fun h => bit h (Ne.symm L.hit)

variable {L} {x y : R.Cox} {h : R.Wall}

theorem split (hx : L.pre x) (hy : L.post y) : L.fence ∈ R.cuts x y :=
  fun e => L.hit ((hx.symm.trans e).trans hy)

theorem encounter (hx : L.pre x) (hy : L.post y) :
    ∃ z ∈ L.room, R.Bet x z y := by
  obtain ⟨z,hz,he,_⟩ := Graph.encounter (split hx hy)
  exact ⟨z,(L.mem_room z).mpr he,hz⟩

theorem link (hx : x ∈ L.room) (hy : y ∈ L.room) (hh : h ∈ R.cuts x y) :
    h = L.fence ∨ R.adj L.tag h.lab :=
  carrier L.fence x y ((L.mem_room x).mp hx) ((L.mem_room y).mp hy) hh

theorem fixed (hh : h ≠ L.fence) (hn : ¬R.adj L.tag h.lab) (hx : x ∈ L.room) :
    R.side x h = R.side L.src h :=
  of_not_not fun e => hn ((link hx L.src_mem e).resolve_left hh)

end Door

end Parafree.Special.Graph

end

/-!
## The order of two consecutive walls
-/

noncomputable section

namespace Parafree.Special.Graph.Door

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

variable {A B : Set R.Cox} {r : R.Cox} {n j : ℕ}

variable {w : R.Cox} {L M N : R.Door}


structure Apart (L M : R.Door) : Prop where
  front : L.post M.src
  rear : M.pre L.dst
  skew : ¬ R.adj L.tag M.tag
  distinct : L.fence ≠ M.fence

theorem Apart.rev (h : L.Apart M) : M.rev.Apart L.rev where
  front := by rw [rev_src,rev_post];exact h.rear
  rear := by rw [rev_dst,rev_pre];exact h.front
  skew := fun he => h.skew (R.sym he)
  distinct := by rw [rev_fence,rev_fence];exact Ne.symm h.distinct

theorem Apart.far (h : L.Apart M) (hx : x ∈ M.room) : L.post x :=
  (fixed h.distinct (fun e => h.skew (R.sym e)) hx).trans h.front

theorem Apart.close (h : L.Apart M) (hx : x ∈ L.room) : M.pre x := by
  have he := h.rev.far (x := x) (by rwa [rev_room])
  rwa [rev_post] at he

theorem Apart.ordered (h : L.Apart M) (hx : M.post x) : L.post x := by
  have hs : M.fence ∈ R.cuts L.dst M.dst := split h.rear rfl
  have he := nested (h := L.fence) (k := M.fence) h.skew L.hit
    ((h.close L.src_mem).trans h.rear.symm) hs hx
  exact he.trans (h.far M.dst_mem)

theorem Apart.ordered_rev (h : L.Apart M) (hx : L.pre x) : M.pre x := by
  have he := h.rev.ordered ((L.rev_post x).mpr hx)
  rwa [rev_post] at he

theorem Apart.gate_wall (h : L.Apart M) (hx : L.pre x)
    (hp : R.Gate M.room x p) (hq : R.Gate M.room L.dst q) (hk : k ∈ R.cuts p q) :
    R.adj L.tag k.lab ∧ R.adj M.tag k.lab := by
  have hl : k ∈ R.cuts x L.dst := hp.contract hq hk
  have h₁ : k ≠ L.fence := fun e => hk (e.symm ▸
    (show R.side p L.fence = R.side q L.fence from
      (h.far hp.mem).trans (h.far hq.mem).symm))
  have h₂ : k ≠ M.fence := fun e => hl (e.symm ▸
    (show R.side x M.fence = R.side L.dst M.fence from
      (h.ordered_rev hx).trans h.rear.symm))
  have hh : k ∈ R.cuts x L.src := fun e =>
    hl (e.trans (R.side_away _ _ (Ne.symm h₁)).symm)
  exact ⟨R.sym (crossing hh hk hx ((h.far hp.mem).trans (h.far hq.mem).symm)
    (split hx (h.far hp.mem))), (link hp.mem hq.mem hk).resolve_left h₂⟩

end Parafree.Special.Graph.Door

end

/-!
## A separating witness for successive occurrences of one stable label
-/

noncomputable section

namespace Parafree.Special.Graph.Door

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

variable {A B : Set R.Cox} {r : R.Cox} {n j : ℕ}

variable {w : R.Cox} {L M N : R.Door}


def shared (L M : R.Door) : Set S := R.link L.tag ∩ R.link M.tag

structure Witness (L M : R.Door) (h : R.Wall) : Prop where
  cut : h ∈ R.cuts L.dst M.src
  different : h.lab ≠ L.tag
  other : h.lab ≠ M.tag
  first : ¬ R.adj L.tag h.lab
  last : ¬ R.adj M.tag h.lab
  thin : R.Clique (L.shared M ∩ R.link h.lab)

structure Separated (L M : R.Door) : Prop extends L.Apart M where
  control : R.Clique (L.shared M) ∨ ∃ h, L.Witness M h

theorem Witness.rev (hw : L.Witness M h) : M.rev.Witness L.rev h where
  cut := by rw [rev_dst,rev_src,R.cuts_symm];exact hw.cut
  different := hw.other
  other := hw.different
  first := hw.last
  last := hw.first
  thin := hw.thin.mono fun _ hh => ⟨⟨hh.1.2,hh.1.1⟩,hh.2⟩

theorem Separated.rev (h : L.Separated M) : M.rev.Separated L.rev := by
  refine ⟨h.toApart.rev,?_⟩
  rcases h.control with hc|⟨k,hk⟩
  · exact Or.inl (hc.mono fun _ hh => ⟨hh.2,hh.1⟩)
  exact Or.inr ⟨k,hk.rev⟩

theorem Witness.distinct (hw : L.Witness M h) : L.fence ≠ M.fence := by
  intro e
  have he : L.tag = M.tag := congrArg Wall.lab e
  have hm : M.src ∈ L.room := (L.mem_room _).mpr (by rw [he,e]; rfl)
  exact hw.first ((link L.dst_mem hm hw.cut).resolve_left (fun f => hw.different (congrArg Wall.lab f)))

theorem separated_of_witness (hl : L.post M.src) (hr : M.pre L.dst)
    (hs : ¬ R.adj L.tag M.tag) (hw : L.Witness M h) : L.Separated M :=
  ⟨⟨hl,hr,hs,hw.distinct⟩,Or.inr ⟨_,hw⟩⟩

theorem separated_of_different (hl : L.post M.src) (hr : M.pre L.dst)
    (hs : ¬ R.adj L.tag M.tag) (he : L.tag ≠ M.tag)
    (hc : R.Clique (L.shared M)) : L.Separated M :=
  ⟨⟨hl,hr,hs,fun h => he (congrArg Wall.lab h)⟩,Or.inl hc⟩

theorem Witness.gate_wall (hw : L.Witness M h) (ha : L.Apart M)
    (hx : L.pre x) (hp : R.Gate M.room x p) (hq : R.Gate M.room L.dst q)
    (hk : k ∈ R.cuts p q) : R.adj h.lab k.lab := by
  have hf : h ≠ M.fence := fun e => hw.other (congrArg Wall.lab e)
  have hl : h ≠ L.fence := fun e => hw.different (congrArg Wall.lab e)
  have hg := fixed hf hw.last hp.mem
  have hg' := fixed hf hw.last hq.mem
  have hv : R.side x h = R.side L.dst h := by
    have hu := nested (h := h) (k := L.fence) (fun e => hw.first (R.sym e))
      (show h ∈ R.cuts M.src L.dst from Ne.symm hw.cut) ha.front
      (show L.fence ∈ R.cuts L.dst L.src from Ne.symm L.hit) hx
    exact hu.trans (fixed hl hw.first L.dst_mem).symm
  have hh : h ∈ R.cuts x p := fun e => hw.cut ((hv.symm.trans e).trans hg)
  exact R.sym (crossing (hp.contract hq hk) hk hv (hg.trans hg'.symm) hh)

theorem Separated.gate_gap [Finite S] (ha : L.Separated M)
    (hx : L.pre x) (hp : R.Gate M.room x p) (hq : R.Gate M.room L.dst q) :
    R.gap p q ≤ Nat.card S := by
  rcases ha.control with hc|⟨h,hw⟩
  · exact hc.cuts fun _ hk => ha.toApart.gate_wall hx hp hq hk
  exact hw.thin.cuts fun _ hk =>
    ⟨ha.toApart.gate_wall hx hp hq hk,hw.gate_wall ha.toApart hx hp hq hk⟩

end Parafree.Special.Graph.Door

end

/-!
## Bounds for the projections of the endpoints
-/

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v

variable {S : Type u} (R : Graph S)


def gateBound (S : Type u) (n : ℕ) := Nat.card S + (n+n+n)

structure Facing (L : R.Door) (A : Set R.Cox) (n : ℕ) (x : R.Cox) : Prop where
  pre : L.pre x
  near : ∀ p, R.Gate L.room x p → R.Near A (gateBound S n) p

variable {R} {a b c d : S} {x y z p q : R.Cox} {l m : List S} {D E : Set S}

variable {h k : R.Wall}

variable {A B : Set R.Cox} {r : R.Cox} {n j : ℕ}

variable {w : R.Cox} {L M N : R.Door}


theorem Facing.start (hc : R.QC A n) (hl : R.Near A n L.src) (hx : R.Near A n x)
    (he : L.pre x) : R.Facing L A n x := by
  refine ⟨he,?_⟩
  intro p hp
  exact (hc.between hx hl (hp.bet _ L.src_mem)).mono (Nat.le_add_left _ _)

theorem Facing.next [Finite S] (ha : L.Separated M)
    (hc : R.QC A n) (hl : R.Near A n M.src) (hr : R.Near A n L.dst)
    (hx : L.pre x) : R.Facing M A n x := by
  refine ⟨ha.toApart.ordered_rev hx,?_⟩
  intro p hp
  obtain ⟨q,hq⟩ := M.gate L.dst
  exact (hc.between hr hl (hq.bet _ M.src_mem)).dist (ha.gate_gap hx hp hq)

theorem Bet.inside {u v : R.Cox} (h : R.Bet x w y)
    (ha : R.Bet x u w) (hb : R.Bet w v y) : R.Bet u w v := by
  intro i e
  by_contra ht
  have hh : R.side x i = R.side u i :=
    bit (fun he => ht ((ha i he).symm.trans he)) ht
  have hs : R.side y i = R.side v i := bit
    (fun he => ht (e.trans ((hb.sym i he).symm.trans he))) (fun he => ht (e.trans he))
  exact ht (hh.symm.trans (h i ((hh.trans e).trans hs.symm)))

theorem Near.subset (hh : R.Near A n p) (h : A ⊆ B) : R.Near B n p := by
  obtain ⟨a,ha,hh⟩ := hh
  exact ⟨a,h ha,hh⟩

theorem Near.to_zero (h : R.Near A 0 p) : p ∈ A := by
  obtain ⟨a,ha,hh⟩ := h
  rwa [gap_zero (Nat.eq_zero_of_le_zero hh)]

end Parafree.Special.Graph

end
