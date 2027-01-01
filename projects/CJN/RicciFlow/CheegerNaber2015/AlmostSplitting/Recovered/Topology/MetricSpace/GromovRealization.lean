/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.GromovPrecompact
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Analysis.Normed.Group.Completeness

/-! Common compact ambient realizations of controlled GH sequences. -/
noncomputable section
open Set Metric Filter Topology Function TopologicalSpace
namespace GromovHausdorff
attribute [local instance] AuxGluingStruct.metric

private theorem exists_compact_realization_aux
    (X : ℕ → Type) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)]
    (hstep : Summable (fun n => ghDist (X n) (X (n + 1)))) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z)
      (e : ∀ n, X n → Z), (∀ n, Isometry (e n)) ∧
      ∃ L : NonemptyCompacts Z,
        Tendsto (fun n => hausdorffDist (range (e n)) (L : Set Z)) atTop (𝓝 0) := by
  let Y := auxGluing X
  have E : ∀ n, GlueSpace (Y n).isom (isometry_optimalGHInjl (X n) (X (n + 1))) =
      (Y (n + 1)).Space := fun n => by rfl
  let c n := cast (E n)
  have ic : ∀ n, Isometry (c n) := fun n x y => by dsimp only [Y, auxGluing]; rfl
  let f : ∀ n, (Y n).Space → (Y (n + 1)).Space := fun n =>
    c n ∘ toGlueL (Y n).isom (isometry_optimalGHInjl (X n) (X n.succ))
  have I : ∀ n, Isometry (f n) := fun n => (ic n).comp (toGlueL_isometry _ _)
  let Z0 := Metric.InductiveLimit I
  let W := UniformSpace.Completion Z0
  let Φ := toInductiveLimit I
  let coeW := ((↑) : Z0 → W)
  let e (n : ℕ) := coeW ∘ Φ n ∘ (Y n).embed
  have he : ∀ n, Isometry (e n) := fun n =>
    UniformSpace.Completion.coe_isometry.comp
      ((toInductiveLimit_isometry _ _).comp (Y n).isom)
  have hn (n : ℕ) : range (e n) =
      range ((coeW ∘ Φ n.succ ∘ c n ∘ toGlueR (Y n).isom
        (isometry_optimalGHInjl (X n) (X n.succ))) ∘ optimalGHInjl (X n) (X n.succ)) := by
    change range (coeW ∘ Φ n ∘ (Y n).embed) = _
    simp only [Φ]
    rw [← toInductiveLimit_commute I]
    simp only [f, ← toGlue_commute, Function.comp_assoc]
  have hsucc (n : ℕ) : range (e n.succ) =
      range ((coeW ∘ Φ n.succ ∘ c n ∘ toGlueR (Y n).isom
        (isometry_optimalGHInjl (X n) (X n.succ))) ∘ optimalGHInjr (X n) (X n.succ)) := rfl
  let F : ℕ → NonemptyCompacts W := fun n =>
    ⟨⟨range (e n), isCompact_range (he n).continuous⟩, range_nonempty _⟩
  have hF : CauchySeq F := by
    refine cauchySeq_of_dist_le_of_summable _ (fun n => ?_) hstep
    change hausdorffDist (range (e n)) (range (e n.succ)) ≤ ghDist (X n) (X n.succ)
    rw [hn n, hsucc n, range_comp, range_comp, hausdorffDist_image,
      hausdorffDist_optimal]
    exact UniformSpace.Completion.coe_isometry.comp
      ((toInductiveLimit_isometry _ _).comp ((ic n).comp (toGlueR_isometry _ _)))
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hF
  let K : Set W := (L : Set W) ∪ ⋃ n, range (e n)
  have hK : IsCompact K := by
    have hk := NonemptyCompacts.isCompact_biUnion_coe_of_isCompact hL.isCompact_insert_range
    simpa only [biUnion_insert, biUnion_range, F] using! hk
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e' (n : ℕ) (x : X n) : K := ⟨e n x, Or.inr (mem_iUnion.mpr ⟨n, mem_range_self x⟩)⟩
  have he' (n : ℕ) : Isometry (e' n) := by
    intro x y
    exact he n x y
  let L' : NonemptyCompacts K :=
    ⟨⟨Subtype.val ⁻¹' (L : Set W),
        (L.isCompact.isClosed.preimage continuous_subtype_val).isCompact⟩,
      by obtain ⟨x, hx⟩ := L.nonempty; exact ⟨⟨x, Or.inl hx⟩, hx⟩⟩
  have hLimage : Subtype.val '' (L' : Set K) = (L : Set W) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, Or.inl hx⟩, hx, rfl⟩
  have himage (n : ℕ) : Subtype.val '' range (e' n) = range (e n) := by
    rw [← range_comp]
    rfl
  have hd (n : ℕ) : hausdorffDist (range (e' n)) (L' : Set K) = dist (F n) L := by
    change _ = hausdorffDist (range (e n)) (L : Set W)
    rw [← himage n, ← hLimage, hausdorffDist_image isometry_subtype_coe]
  refine ⟨K, inferInstance, inferInstance, e', he', L', ?_⟩
  simpa only [hd, dist_self] using hL.dist (tendsto_const_nhds (x := L))

/-- A sequence with summably small consecutive GH distances has actual
isometric embeddings in one compact metric space and a compact Hausdorff limit. -/
theorem exists_compact_realization_of_summable_ghDist
    (X : ℕ → Type*) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)]
    (hstep : Summable (fun n => ghDist (X n) (X (n + 1)))) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z)
      (e : ∀ n, X n → Z), (∀ n, Isometry (e n)) ∧
      ∃ L : NonemptyCompacts Z,
        Tendsto (fun n => hausdorffDist (range (e n)) (L : Set Z)) atTop (𝓝 0) := by
  classical
  let Y (n : ℕ) := (toGHSpace (X n)).Rep
  have hY (n : ℕ) : ghDist (Y n) (Y (n + 1)) = ghDist (X n) (X (n + 1)) := by
    simp only [ghDist, Y, GHSpace.toGHSpace_rep]
  obtain ⟨Z, mZ, cZ, e, he, L, hL⟩ := exists_compact_realization_aux Y
    (by simpa only [hY] using hstep)
  let a (n : ℕ) : X n ≃ᵢ Y n :=
    (toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp
      (GHSpace.toGHSpace_rep (toGHSpace (X n))).symm).some
  refine ⟨Z, mZ, cZ, fun n => e n ∘ a n, fun n => (he n).comp (a n).isometry, L, ?_⟩
  simpa only [range_comp, IsometryEquiv.range_eq_univ, image_univ] using hL

/-- Every Cauchy sequence of compact metric spaces has a subsequence realized
by actual isometric embeddings in a common compact ambient space. -/
theorem exists_compact_realization_subseq_of_cauchy_toGHSpace
    (X : ℕ → Type*) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] (hX : CauchySeq (fun n => toGHSpace (X n))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z)
        (e : ∀ n, X (φ n) → Z), (∀ n, Isometry (e n)) ∧
        ∃ L : NonemptyCompacts Z,
          Tendsto (fun n => hausdorffDist (range (e n)) (L : Set Z)) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, hs⟩ := Metric.exists_subseq_summable_dist_of_cauchySeq
    (fun n => toGHSpace (X n)) hX
  refine ⟨φ, hφ, exists_compact_realization_of_summable_ghDist (fun n => X (φ n)) ?_⟩
  simpa only [ghDist, dist_comm] using hs

/-- Uniform finite covering and diameter bounds yield a common compact ambient
realization of a subsequence, including actual embeddings and a Hausdorff limit. -/
theorem exists_compact_realization_subseq_of_finset_covers
    (X : ℕ → Type*) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] {C : ℝ} {u : ℕ → ℝ} {K : ℕ → ℕ}
    (hu : Tendsto u atTop (𝓝 0))
    (hdiam : ∀ i, diam (univ : Set (X i)) ≤ C)
    (hcover : ∀ i n, ∃ s : Finset (X i), s.card ≤ K n ∧
      ∀ y : X i, ∃ x ∈ s, dist y x < u n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z)
        (e : ∀ n, X (φ n) → Z), (∀ n, Isometry (e n)) ∧
        ∃ L : NonemptyCompacts Z,
          Tendsto (fun n => hausdorffDist (range (e n)) (L : Set Z)) atTop (𝓝 0) := by
  obtain ⟨p, φ, hφ, hp⟩ := exists_tendsto_subseq_toGHSpace_of_finset_covers X hu hdiam hcover
  obtain ⟨ψ, hψ, Z, mZ, cZ, e, he, L, hL⟩ :=
    exists_compact_realization_subseq_of_cauchy_toGHSpace (fun n => X (φ n)) hp.cauchySeq
  exact ⟨φ ∘ ψ, hφ.comp hψ, Z, mZ, cZ, e, he, L, hL⟩

/-- Hausdorff convergence of actual isometric images gives convergence of the
original compact spaces to the same compact limit in the canonical GH space. -/
theorem tendsto_toGHSpace_of_hausdorff_realization
    (X : ℕ → Type*) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] {Z : Type*} [MetricSpace Z]
    (e : ∀ n, X n → Z) (he : ∀ n, Isometry (e n)) (L : NonemptyCompacts Z)
    (hL : Tendsto (fun n => hausdorffDist (range (e n)) (L : Set Z)) atTop (𝓝 0)) :
    Tendsto (fun n => toGHSpace (X n)) atTop (𝓝 (toGHSpace L)) := by
  let F : ℕ → NonemptyCompacts Z := fun n =>
    ⟨⟨range (e n), isCompact_range (he n).continuous⟩, range_nonempty _⟩
  have hF : Tendsto F atTop (𝓝 L) := tendsto_iff_dist_tendsto_zero.mpr hL
  have hid (n : ℕ) : (F n).toGHSpace = toGHSpace (X n) := by
    apply toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
    exact ⟨(he n).isometryEquivOnRange.symm⟩
  exact (toGHSpace_continuous.tendsto L |>.comp hF).congr (fun n => hid n)
end GromovHausdorff
