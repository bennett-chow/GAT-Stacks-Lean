/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedVaryingSmoothLocusTransport
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus
import RicciFlow.VolumeDichotomy.ClosedRebasedNativeConvergence

/-! # The smooth locus on a subsequence of the prescribed closed flows

Reindexing the convergence atlas and reindexing the closed presentation use
different dependent families. At each selected source index, both have the same
points, backward kernels, comparison embeddings and regular chart bounds.
-/

noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

private theorem smoothExtractDomain {I U : ℕ → Set ℝ} {A B : Set ℝ}
    (incl : ∀ i, U i ⊆ I i) (lim : B ⊆ A) (o : Option ℕ) :
    o.elim B U ⊆ o.elim A I := by
  cases o with
  | none => exact lim
  | some i => exact incl i

/-- Restriction and extraction retain the full smooth witness at a fixed point
of the fixed limit restriction. Only the known source slots are reduced. -/
theorem varying_restricted_mem_smoothSet_subsequence
    {I U : ℕ → Set ℝ} {A B J : Set ℝ} (P : ∀ n, MetricFlowPair.{u} (I n))
    (Q : MetricFlowPair.{u} A)
    (C : Correspondence.{u, v} (fun o => (varyingFamily P Q o).flow) A)
    (incl : ∀ i, U i ⊆ I i) (lim : B ⊆ A) (σ : ℕ → ℕ) :
    let hU := smoothExtractDomain incl lim
    let hV := smoothExtractDomain (fun i => incl (σ i)) lim
    let V := varyingFamily (fun i => P (σ i)) Q
    let R o := ((varyingFamily P Q) o).restrict (hU o)
    let T o := (V o).restrict (hV o)
    let C₁ := originalRestrictedRowCorrespondence V (varyingReindex C σ) hV lim
    let C₂ := (originalRestrictedRowCorrespondence (varyingFamily P Q) C hU lim).reindex
      (Option.map σ)
    ∀ (a : ∀ o, (T o).times.OrdConnected) (b : ∀ o, (T o).times.Nontrivial)
      (c : RegularPartsCompatible T) (a' : ∀ o : Option ℕ, (R (o.map σ)).times.OrdConnected)
      (b' : ∀ o : Option ℕ, (R (o.map σ)).times.Nontrivial)
      (c' : RegularPartsCompatible (fun o => R (o.map σ)))
      (z : (Q.restrict lim).flow.SpaceTime),
      z ∈ smoothSet C₂ J a' b' c' → z ∈ smoothSet C₁ J a b c := by
  intro hU hV V R T C₁ C₂ a b c a' b' c' z hz
  obtain ⟨w⟩ := hz
  refine ⟨{ scale := w.scale
            scale_pos := w.scale_pos
            point := w.point
            converges := ?_
            regular := w.regular
            unscathed := ?_
            curvature := ?_
            volume := ?_
            terminal := ?_ }⟩
  · refine ⟨w.converges.1, fun d e hde => ?_⟩
    obtain ⟨base, late, exc, meas, cover, vanishes, close⟩ := w.converges.2 d e hde
    exact ⟨base, late, exc, meas, cover, vanishes, close⟩
  · exact w.unscathed
  · exact w.curvature
  · exact w.volume
  · intro top
    exact ⟨(w.terminal top).density, (w.terminal top).noVanishing⟩

end RicciFlow.VolumeDichotomy

namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

private theorem originalOpenPairAtNone :
    P.originalOpenPairs none = Q.restrict (Iio_subset_Iic_self (a := h)) := rfl

private theorem originalOpenPairs_selected_heq (σ : ℕ → ℕ) (hσ : StrictMono σ) (o : Option ℕ) :
    HEq ((P.subsequence σ hσ.tendsto_atTop).originalOpenPairs o)
      (P.originalOpenPairs (o.map σ)) := by
  cases o with
  | some i => rfl
  | none =>
    exact heq_of_eq (((P.subsequence σ hσ.tendsto_atTop).originalOpenPairAtNone).trans
      P.originalOpenPairAtNone.symm)

/-- The native open locus for the extracted presentation agrees with the locus
for the reindexed correspondence, with all witness clauses on those same rows. -/
theorem originalOpenSmoothLocus_subsequence (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    let S := P.original_strict_past_setting full hH
    @Eq (Set (Q.restrict (Iio_subset_Iic_self (a := h))).flow.SpaceTime)
      ((P.subsequence σ hσ.tendsto_atTop).originalOpenSmoothLocus full hH)
      (smoothSet (P := fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅
        (fun o => S.ordConnected_times (o.map σ))
        (fun o => P.originalOpenPairs_nontrivial full (o.map σ))
        (fun o => S.regularPartsCompatible' (o.map σ))) := by
  intro S
  let D := P.subsequence σ hσ.tendsto_atTop
  exact varying_restricted_smoothSet_subsequence
    (fun i => closedPoleHeatPair hh (P.depth i) (P.metric i) (P.ricciFlow i) (P.pole i))
    Q P.comparison (fun _ => Ioo_subset_Icc_self) Iio_subset_Iic_self σ
    (D.original_strict_past_setting full hH).ordConnected_times
    (D.originalOpenPairs_nontrivial full)
    (D.original_strict_past_setting full hH).regularPartsCompatible'
    (fun o => S.ordConnected_times (o.map σ))
    (fun o => P.originalOpenPairs_nontrivial full (o.map σ))
    (fun o => S.regularPartsCompatible' (o.map σ))

/-- A smooth witness on selected original rows is a witness at the same fixed
limit point for the extracted presentation, using those very same closed rows. -/
theorem originalSelectedSmoothLocus_mem_subsequence (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (z : (Q.restrict (Iio_subset_Iic_self (a := h))).flow.SpaceTime)
    (hz : z ∈ P.originalSelectedSmoothLocus full hH σ) :
    z ∈ (P.subsequence σ hσ.tendsto_atTop).originalOpenSmoothLocus full hH := by
  let S := P.original_strict_past_setting full hH
  let D := P.subsequence σ hσ.tendsto_atTop
  exact varying_restricted_mem_smoothSet_subsequence
    (fun i => closedPoleHeatPair hh (P.depth i) (P.metric i) (P.ricciFlow i) (P.pole i))
    Q P.comparison (fun _ => Ioo_subset_Icc_self) Iio_subset_Iic_self σ
    (D.original_strict_past_setting full hH).ordConnected_times
    (D.originalOpenPairs_nontrivial full)
    (D.original_strict_past_setting full hH).regularPartsCompatible'
    (fun o => S.ordConnected_times (o.map σ))
    (fun o => P.originalOpenPairs_nontrivial full (o.map σ))
    (fun o => S.regularPartsCompatible' (o.map σ)) z hz

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
