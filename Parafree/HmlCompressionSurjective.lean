module

public import Parafree.HmlPathReturn

/-!
# Surjectivity on fundamental groups via a homotopy fixed on the central piece
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

namespace Routes

open Path.Homotopic.Quotient

variable {Y : Type} [TopologicalSpace Y]


variable {S : Set Y} {o : Y} {α : Type} {T : α → Set Y}

theorem loop_to_center (ho : o ∈ S) (hs : IsPathConnected S)
    (ht : ∀ i, IsPathConnected (T i)) (hd : ∀ i, Return S (T i))
    (hi : ∀ i, (S ∩ T i).Nonempty)
    (hu : ∀ i j x, x ∈ T i → x ∈ T j → i = j)
    (cover : ∀ y, y ∈ S ∨ ∃ i, y ∈ T i)
    (H : C(Y,C(I,Y))) (h₀ : ∀ y, H y 0 = y) (fix : ∀ t, H o t = o)
    (hl : ∀ x, ∃ U ∈ 𝓝 x, MapsTo (fun y => H y 1) U S ∨
      ∃ i, MapsTo (fun y => H y 1) U (T i))
    (p : Path o o) : ∃ q : Path o o, (∀ t, q t ∈ S) ∧ mk p = mk q := by
  have pick (y : Y) : ∃ a : Path o y, (y ∈ S → ∀ t, a t ∈ S) ∧
      ∀ i, y ∈ T i → BasedIn S (T i) a := by
    by_cases hy : y ∈ S
    · obtain ⟨p,hp⟩ := hs.joinedIn o ho y hy
      exact ⟨p,fun _ => hp,fun _ h => based_inside hp h⟩
    obtain ⟨i,h⟩ := (cover y).resolve_left hy
    obtain ⟨x,hx⟩ := hi i
    obtain ⟨u,hu₀⟩ := hs.joinedIn o ho _ hx.1
    obtain ⟨v,hv⟩ := (ht i).joinedIn _ hx.2 _ h
    refine ⟨u.trans v,fun h' => (hy h').elim,fun j hj => ?_⟩
    obtain rfl := hu i j y h hj
    exact ⟨x,u,v,hu₀,hv,rfl⟩
  choose r hr hk using pick
  let q : Path o o := ⟨⟨fun t => H (p t) 1,(H.continuous.comp p.continuous).eval continuous_const⟩,
    by change H (p 0) 1 = _; rw [p.source,fix],by change H (p 1) 1 = _; rw [p.target,fix]⟩
  have hh : p.Homotopic q := by
    let W : C(I × I,Y) := ⟨fun a => H (p a.2) a.1,
      (H.continuous.comp (p.continuous.comp continuous_snd)).eval continuous_fst⟩
    refine ⟨⟨⟨W,fun t => h₀ _,fun _ => rfl⟩,fun t s h => ?_⟩⟩
    change H (p s) t = p s
    rcases h with rfl|rfl
    · rw [p.source,fix]
    rw [p.target,fix]
  apply span_return r (hr _ ho)
  apply span_hom r hh.symm
  apply span_along r ho
  intro t
  obtain ⟨U,hU,h⟩ := hl (p t)
  obtain ⟨V,hV,hv⟩ := part_small p.toContinuousMap t hU
  refine ⟨V,hV,fun a ha b hb => ?_⟩
  rcases h with h | ⟨i,h⟩
  · have hin (s) (hs : s ∈ V) : p s ∈ U := by
      have h' := hv s hs s hs 0
      rw [Path.source] at h'
      exact h'
    exact span_conjugate r (hr _ (h (hin a ha))) (hr _ (h (hin b hb))) (fun u => h (hv a ha b hb u))
  exact span_side r (hd i) (fun y h' => hk y i h') _ (fun u => h (hv a ha b hb u))

theorem onto_of_return {A : Type} [TopologicalSpace A] (e : C(A,Y)) (he : IsEmbedding e)
    (a : A) (h : ∀ p : Path (e a) (e a), ∃ q : Path (e a) (e a),
      (∀ t, q t ∈ range e) ∧ mk p = mk q) : Function.Surjective (FundamentalGroup.map e a) := by
  intro g
  obtain ⟨p,rfl⟩ := cls_surj g
  obtain ⟨q,hq,ht⟩ := h p
  choose v hv using hq
  have hc : Continuous v := he.continuous_iff.mpr (by
    rw [show (⇑e ∘ v) = q from funext hv]
    exact q.continuous)
  let u : Path a a := ⟨⟨v,hc⟩,he.injective ((hv 0).trans q.source),he.injective ((hv 1).trans q.target)⟩
  refine ⟨cls u,?_⟩
  change mk (u.map e.continuous) = mk p
  rw [show u.map e.continuous = q from Path.ext (funext hv),ht]

end Routes

end Slicing

end Parafree.Pro.Homology.Transport

end

