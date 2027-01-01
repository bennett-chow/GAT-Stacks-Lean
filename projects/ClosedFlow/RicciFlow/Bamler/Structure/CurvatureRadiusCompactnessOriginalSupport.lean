/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportAmbientRegularChart
import RicciFlow.Bamler.Spacetime.RegularPartDistance
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Bamler.MetricFlow.ChartRealization

/-! # Exact original ball volumes in the full terminal support flow

At a strict-past regular point, the actual full-support regular slice ball has
the original Riemannian volume at the same radius. The terminal support point
remains in the flow. This connects original noncollapsing to the source balls
used by the actual parabolic-stage lower-volume transfer for III `Lem_tdrrm_h`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal
universe u
namespace Bamler.SmoothFlow
open MetricFlow
variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {J : Set ℝ}
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- The full supported flow has the original regular slice distance at each
strict-past time, including between arbitrary supported points. -/
theorem regularSliceEDist_ricciFlowHeatKernelSupport
    (hJ : J.OrdConnected) (hl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {T : ℝ} (hT : IsGreatest J T) (pole : M) :
    let F := (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hf hK).conjugateHeatKernelOfGreatest hT pole)).flow
    ∀ (t : J), (t : ℝ) < T → ∀ x y : F.Slice t,
      F.regularSliceEDist t x y = riemannianEDistOf (I := 𝓡 n) (g t) x.val y.val := by
  intro F t htt x y
  let c := ricciFlowHeatKernelSupportRegularChart hJ hl hf hK hT pole
  have ht : (t : ℝ) ∈ c.openTimes := ⟨⟨t.2, htt⟩, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds htt))⟩
  exact le_antisymm (F.regularSliceEDist_le_riemannianEDistOf (t := t) c ht x.val y.val)
    (F.edist_le_regularSliceEDist (t := t) x y)

/-- Every strict-past actual regular ball in the full terminal support flow
has exactly its original Riemannian volume, with no radius loss. -/
theorem sliceVolume_ball_ricciFlowHeatKernelSupport
    (hJ : J.OrdConnected) (hl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {T : ℝ} (hT : IsGreatest J T) (pole : M) :
    let F := (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hf hK).conjugateHeatKernelOfGreatest hT pole)).flow
    ∀ (hIn : J.Nontrivial)
      (hc : ∀ a b : F.RegularChart, a.toRegularPartChart.Compatible b.toRegularPartChart)
      (q : F.regularPart), (q.val.time : ℝ) < T → ∀ r : ℝ,
      (F.regularPartSpacetime hJ hIn hc).sliceVolume q.val.time
        ((F.regularPartSpacetime hJ hIn hc).sliceBall q r) =
        riemannianVolumeMeasure (𝓡 n) M (g q.val.time)
          (riemannianBallOf (g q.val.time) q.val.point.val r) := by
  rintro F hIn hc ⟨⟨t, a⟩, ha⟩ htt r
  let S := F.regularPartSpacetime hJ hIn hc
  let c := ricciFlowHeatKernelSupportRegularChart hJ hl hf hK hT pole
  have ht : (t : ℝ) ∈ c.openTimes := ⟨⟨t.2, htt⟩, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds htt))⟩
  have hcenter : c.toRegularPartChart (a.val, ⟨t, ht⟩) = ⟨⟨t, a⟩, ha⟩ := Subtype.ext rfl
  apply le_antisymm
  · apply RicciFlowSpacetime.sliceVolume_le_of_subset_chartSliceImage
      (𝓢 := S) (φ := c.toRegularPartChart) ⟨c, rfl⟩ ht
    intro z hz
    have hzt : z.val.time = t := Subtype.ext hz.1
    rcases z with ⟨⟨s, b⟩, hb⟩
    dsimp only at hzt
    subst s
    refine ⟨b.val, ?_, ht, Subtype.ext rfl⟩
    have hd := hz.2
    change S.sliceEDist t ⟨⟨t, a⟩, ha⟩ ⟨⟨t, b⟩, hb⟩ < ENNReal.ofReal r at hd
    rw [F.regularPartSpacetime_sliceEDist hJ hIn hc t a b ha hb,
      regularSliceEDist_ricciFlowHeatKernelSupport hJ hl hf hK hT pole t htt] at hd
    exact hd
  · have h := c.volume_riemannianBallOf_le_sliceVolume hJ hIn hc a.val ht r
    change riemannianVolumeMeasure (𝓡 n) M (g t) (riemannianBallOf (g t) a.val r) ≤
      S.sliceVolume t (S.sliceBall (c.toRegularPartChart (a.val, ⟨t, ht⟩)) r) at h
    rw [hcenter] at h
    exact h

end Bamler.SmoothFlow
