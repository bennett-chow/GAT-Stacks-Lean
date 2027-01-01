/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.AnchoredSweep
import DifferentialGeometry.Topology.Connected.ClosedCover
import DifferentialGeometry.Topology.Manifold.BicollarComponents

/-!
# Trimming an open band from the two sides of a collar

The closure of either side is the union of its trimmed part and a closed
half band. Their intersection is the copy of the link at the outer endpoint.
Qin's theorem on a closed cover with preconnected intersection then shows
that each trimmed side is preconnected.
-/

open Set Topology
open DifferentialGeometry.Topology.ThreeManifold
noncomputable section

namespace BryantBlueprint.SphericalEnd

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]

/-- The open middle band with axial half-width `b`. -/
def openCollarBand (e : A × ℝ → X) (b : ℝ) := e '' (univ ×ˢ Ioo (-b) b)

variable [CompactSpace A] [ConnectedSpace A] [T2Space X]

private theorem isPreconnected_trim (e : A × ℝ → X) (he : IsOpenEmbedding e)
    {U : Set X} (hconn : IsPreconnected U) {b c : ℝ} (hb : 0 < b)
    (hfront : frontier U ⊆ openCollarBand e b)
    (hedge : c = -b ∨ c = b)
    (hedge_mem : ∀ a, e (a, c) ∈ closure U)
    (hedge_unique : ∀ a t, e (a, t) ∈ closure U → (t = -b ∨ t = b) → t = c) :
    IsPreconnected (U \ openCollarBand e b) := by
  let W := e '' (univ ×ˢ Icc (-b) b)
  let B := openCollarBand e b
  have hBW : B ⊆ W := image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hB : IsOpen B := he.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hW : IsClosed W := ((isCompact_univ.prod isCompact_Icc).image he.continuous).isClosed
  have htrim : U \ B = closure U \ B := by
    apply Subset.antisymm (sdiff_subset_sdiff_left subset_closure)
    rintro x ⟨hx, hb'⟩
    exact ⟨by_contra fun hn => hb' (hfront ⟨hx, fun hi => hn (interior_subset hi)⟩), hb'⟩
  rw [show openCollarBand e b = B from rfl, htrim]
  apply DifferentialGeometry.Topology.isPreconnected_left_of_isClosed_union
    (isClosed_closure.sdiff hB) (isClosed_closure.inter hW)
  · have hu : (closure U \ B) ∪ (closure U ∩ W) = closure U := by
      ext x
      exact ⟨fun h => h.elim And.left And.left, fun h => by
        by_cases hx : x ∈ B
        · exact Or.inr ⟨h, hBW hx⟩
        · exact Or.inl ⟨h, hx⟩⟩
    rw [hu]
    exact hconn.closure
  · have hi : (closure U \ B) ∩ (closure U ∩ W) = range (fun a => e (a, c)) := by
      ext x
      constructor
      · rintro ⟨⟨hxU, hxb⟩, _, ⟨⟨a,t⟩, ⟨_, ht⟩, rfl⟩⟩
        have hne : t ∉ Ioo (-b) b := fun h => hxb ⟨(a,t), ⟨mem_univ _, h⟩, rfl⟩
        have ht' : t = -b ∨ t = b := by
          rcases eq_or_lt_of_le ht.1 with h | h
          · exact Or.inl h.symm
          · exact Or.inr (ht.2.eq_of_not_lt fun h' => hne ⟨h, h'⟩)
        exact ⟨a, congrArg (fun z => e (a,z)) (hedge_unique a t hxU ht').symm⟩
      · rintro ⟨a, rfl⟩
        have hc : c ∈ Icc (-b) b := by
          rcases hedge with h | h <;> rw [h] <;> constructor <;> linarith
        refine ⟨⟨hedge_mem a, ?_⟩, hedge_mem a, ⟨(a,c), ⟨mem_univ _, hc⟩, rfl⟩⟩
        rintro ⟨⟨a',t⟩, ⟨_, ht⟩, h⟩
        have ht' : t = c := congrArg Prod.snd (he.injective h)
        rcases hedge with h' | h'
        · exact ht.1.ne (ht'.trans h').symm
        · exact ht.2.ne (ht'.trans h')
    rw [hi]
    exact (isConnected_range
      (he.continuous.comp (continuous_id.prodMk continuous_const))).isPreconnected

variable [ConnectedSpace X] [LocallyPathConnectedSpace X] {e : A → X}

theorem isPreconnected_trimmed_negativeSide (c : TwoSidedCollar e)
    (h : ¬ IsConnected c.complement) {b : ℝ} (hb : 0 < b) :
    IsPreconnected (c.negativeSide \ openCollarBand c.toFun b) := by
  apply isPreconnected_trim c.toFun c.isOpenEmbedding_toFun
    c.isConnected_negativeSide.isPreconnected hb (c := -b)
  · rw [c.frontier_negativeSide_of_disconnected h]
    rintro x ⟨a, rfl⟩
    exact ⟨(a,0), ⟨mem_univ _, neg_lt_zero.mpr hb, hb⟩, c.zero_eq a⟩
  · exact Or.inl rfl
  · exact fun a => (c.toFun_mem_closure_negativeSide_iff h a _).mpr (by linarith)
  · intro a t hU ht
    exact ht.resolve_right fun h' => (not_lt_of_ge
      ((c.toFun_mem_closure_negativeSide_iff h a _).mp hU)) (h' ▸ hb)

theorem isPreconnected_trimmed_positiveSide (c : TwoSidedCollar e)
    (h : ¬ IsConnected c.complement) {b : ℝ} (hb : 0 < b) :
    IsPreconnected (c.positiveSide \ openCollarBand c.toFun b) := by
  apply isPreconnected_trim c.toFun c.isOpenEmbedding_toFun
    c.isConnected_positiveSide.isPreconnected hb (c := b)
  · rw [c.frontier_positiveSide_of_disconnected h]
    rintro x ⟨a, rfl⟩
    exact ⟨(a,0), ⟨mem_univ _, neg_lt_zero.mpr hb, hb⟩, c.zero_eq a⟩
  · exact Or.inr rfl
  · exact fun a => (c.toFun_mem_closure_positiveSide_iff h a _).mpr hb.le
  · intro a t hU ht
    exact ht.resolve_left fun h' => (not_lt_of_ge
      ((c.toFun_mem_closure_positiveSide_iff h a _).mp hU)) (h' ▸ neg_lt_zero.mpr hb)


/-- From a separating collar with an identified relatively compact side, form the
data used by the sweep theorem. Noncompactness of the trimmed exterior follows
from noncompactness of the whole space and compactness of the closed band. -/
theorem exists_neckSides_of_compact_side [NoncompactSpace X] (c : TwoSidedCollar e)
    (h : ¬ IsConnected c.complement) {b : ℝ} (hb : 0 < b)
    (hbounded : IsCompact (closure c.negativeSide) ∨ IsCompact (closure c.positiveSide)) :
    ∃ N : NeckSides X, N.middle = range e ∧ N.band = openCollarBand c.toFun b ∧
      frontier N.cap = range e ∧ N.cap.Nonempty := by
  let B := openCollarBand c.toFun b
  let W := c.toFun '' (univ ×ˢ Icc (-b) b)
  have hBW : B ⊆ W := image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hcW : IsCompact W := (isCompact_univ.prod isCompact_Icc).image
    c.isOpenEmbedding_toFun.continuous
  have hsub : range e ⊆ B := by
    rintro x ⟨a, rfl⟩
    exact ⟨(a,0), ⟨mem_univ _, neg_lt_zero.mpr hb, hb⟩, c.zero_eq a⟩
  have build (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
      (hu : U ∪ V = (range e)ᶜ) (hK : IsCompact (closure U))
      (h₁ : IsPreconnected (U \ B)) (h₂ : IsPreconnected (V \ B)) (hf : frontier U = range e)
      (hn : U.Nonempty) : ∃ N : NeckSides X, N.middle = range e ∧ N.band = B ∧
          frontier N.cap = range e ∧ N.cap.Nonempty := by
    have hbig : ¬ IsCompact (closure (V \ B)) := by
      intro hsm
      have hcover : (closure U ∪ W) ∪ closure (V \ B) = univ := by
        apply eq_univ_of_forall
        intro x
        by_cases hB : x ∈ B
        · exact Or.inl (Or.inr (hBW hB))
        have hside : x ∈ U ∪ V := by rw [hu]; exact fun hm => hB (hsub hm)
        exact hside.elim (fun hx => Or.inl (Or.inl (subset_closure hx)))
          (fun hx => Or.inr (subset_closure ⟨hx, hB⟩))
      exact ((hK.union hcW).union hsm).ne_univ hcover
    exact ⟨⟨range e, U, V, B, hU, hV, hd, hu, hsub, hK, h₁, h₂, hbig⟩, rfl, rfl, hf, hn⟩
  have hu : c.negativeSide ∪ c.positiveSide = (range e)ᶜ :=
    c.complement_eq_negativeSide_union_positiveSide.symm
  have hd := c.disjoint_negativeSide_positiveSide_of_disconnected h
  have hn := isPreconnected_trimmed_negativeSide c h hb
  have hp := isPreconnected_trimmed_positiveSide c h hb
  rcases hbounded with hK | hK
  · exact build _ _ c.isOpen_negativeSide c.isOpen_positiveSide hd hu hK hn hp
      (c.frontier_negativeSide_of_disconnected h) c.isConnected_negativeSide.nonempty
  · exact build _ _ c.isOpen_positiveSide c.isOpen_negativeSide hd.symm (union_comm .. |>.trans hu)
      hK hp hn (c.frontier_positiveSide_of_disconnected h) c.isConnected_positiveSide.nonempty

end BryantBlueprint.SphericalEnd
