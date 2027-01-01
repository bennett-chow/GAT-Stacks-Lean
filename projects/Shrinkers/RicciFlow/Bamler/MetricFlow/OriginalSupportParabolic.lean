/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportPastRegularChart
import RicciFlow.Bamler.Spacetime.RegularPartDistance
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Bamler.MetricFlow.ChartRealization
import RicciFlow.Bamler.MetricFlow.OriginalSupportRegularBalls
import RicciFlow.Bamler.MetricFlow.RegularChartRelativeOpenUnscathed
/-! # Original strict-past support parabolic neighborhoods
The original fixed-space worldlines identify the whole ordinary open parabolic
neighborhood at its unchanged radius and nominal time budgets. Compactness gives
open unscathedness, and original metric curvature bounds transfer to every atlas
chart. Only times in the actual support strict-past carrier are used.
These are input bridges for corrected Bamler III §15(g), not its limit theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry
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
/-- The actual strict-past support spacetime is open unscathed at every positive radius. -/
theorem isOpenUnscathed_ricciFlowHeatKernelSupportPast
    (hJ : J.OrdConnected) (hl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {T : ℝ} (hT : IsGreatest J T) (pole : M) :
    let F := (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hf hK).conjugateHeatKernelOfGreatest hT pole)).flow.restrict
        (inter_subset_left : J ∩ Iio T ⊆ J)
    let c := ricciFlowHeatKernelSupportPastRegularChart hJ hl hf hK hT pole
    ∀ (hIn : (J ∩ Iio T).Nontrivial)
      (hcompat : ∀ a b : F.RegularChart, a.toRegularPartChart.Compatible b.toRegularPartChart)
      (t : ↥(J ∩ Iio T)) (x : M) (r Tm Tp : ℝ),
    let S := F.regularPartSpacetime (hJ.inter ordConnected_Iio) hIn hcompat
    let center := c.toRegularPartChart (x, ⟨t, t.2, self_mem_nhdsWithin⟩)
    0 < r → S.IsOpenUnscathed center r Tm Tp := by
  intro F c hIn hcompat t x r Tm Tp S center hr
  let : CompactSpace c.Carrier := (inferInstance : CompactSpace M)
  exact c.isOpenUnscathed_toRegularPartChart_of_relative_window
    (hJ.inter ordConnected_Iio) hIn hcompat x ⟨t.2, self_mem_nhdsWithin⟩ hr
    (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))
    (fun _ hs => ⟨hs.2, self_mem_nhdsWithin⟩)

/-- Exact original fixed-space worldlines describe the WHOLE open parabolic neighborhood. -/
theorem mem_openParabolicNbhd_ricciFlowHeatKernelSupportPast
    (hJ : J.OrdConnected) (hl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {T : ℝ} (hT : IsGreatest J T) (pole : M) :
    let F := (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hf hK).conjugateHeatKernelOfGreatest hT pole)).flow.restrict
        (inter_subset_left : J ∩ Iio T ⊆ J)
    let c := ricciFlowHeatKernelSupportPastRegularChart hJ hl hf hK hT pole
    ∀ (hIn : (J ∩ Iio T).Nontrivial)
      (hcompat : ∀ a b : F.RegularChart, a.toRegularPartChart.Compatible b.toRegularPartChart)
      (t : ↥(J ∩ Iio T)) (x : M) (r Tm Tp : ℝ),
    let S := F.regularPartSpacetime (hJ.inter ordConnected_Iio) hIn hcompat
    let center := c.toRegularPartChart (x, ⟨t, t.2, self_mem_nhdsWithin⟩)
    ∀ z : F.regularPart, z ∈ S.openParabolicNbhd center r Tm Tp ↔
      ∃ y ∈ riemannianBallOf (g t) x r, ∃ s : ↥(J ∩ Iio T),
        (s : ℝ) ∈ Ioo ((t : ℝ) - Tm) ((t : ℝ) + Tp) ∧
        c.toRegularPartChart (y, ⟨s, s.2, self_mem_nhdsWithin⟩) = z := by
  intro F c hIn hcompat t x r Tm Tp S center z
  have hb := sliceBall_ricciFlowHeatKernelSupportPast hJ hl hf hK hT pole hIn hcompat t x r
  constructor
  · intro hz
    obtain ⟨y, hy, s, _, hsurv⟩ := S.mem_parabolicNbhd.mp hz.1
    have hy' : y ∈ (fun q : M =>
        c.toRegularPartChart (q, ⟨t, t.2, self_mem_nhdsWithin⟩)) ''
          riemannianBallOf (g t) x r := hb ▸ hy
    obtain ⟨q, hq, rfl⟩ := hy'
    have hsJ := hsurv.mem_interval
    refine ⟨q, hq, ⟨s, hsJ⟩, ?_, ?_⟩
    · have hztime : S.time z ∈ Ioo ((t : ℝ) - Tm) ((t : ℝ) + Tp) := hz.2
      exact hsurv.time_eq ▸ hztime
    · exact (RicciFlowSpacetime.survivesTo_chart_of_mem_times (𝓢 := S)
        (φ := c.toRegularPartChart) ⟨c, rfl⟩ q
        ⟨t.2, self_mem_nhdsWithin⟩ ⟨hsJ, self_mem_nhdsWithin⟩).unique hsurv
  · rintro ⟨y, hy, s, hs, rfl⟩
    refine ⟨S.mem_parabolicNbhd.mpr ?_, hs⟩
    refine ⟨c.toRegularPartChart (y, ⟨t, t.2, self_mem_nhdsWithin⟩), ?_,
      s, ⟨hs.1.le, hs.2.le⟩, ?_⟩
    · exact hb.symm ▸ (mem_image_of_mem _ hy)
    · exact RicciFlowSpacetime.survivesTo_chart_of_mem_times (𝓢 := S)
        (φ := c.toRegularPartChart) ⟨c, rfl⟩ y
        ⟨t.2, self_mem_nhdsWithin⟩ ⟨s.2, self_mem_nhdsWithin⟩

/-- Original curvature bounds transfer at the SAME radius and nominal time budgets. -/
theorem rmBoundedOn_openParabolicNbhd_ricciFlowHeatKernelSupportPast
    (hJ : J.OrdConnected) (hl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {T : ℝ} (hT : IsGreatest J T) (pole : M) :
    let F := (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hJ hf hK).conjugateHeatKernelOfGreatest hT pole)).flow.restrict
        (inter_subset_left : J ∩ Iio T ⊆ J)
    let c := ricciFlowHeatKernelSupportPastRegularChart hJ hl hf hK hT pole
    ∀ (hIn : (J ∩ Iio T).Nontrivial)
      (hcompat : ∀ a b : F.RegularChart, a.toRegularPartChart.Compatible b.toRegularPartChart)
      (t : ↥(J ∩ Iio T)) (x : M) (r Tm Tp : ℝ),
    let S := F.regularPartSpacetime (hJ.inter ordConnected_Iio) hIn hcompat
    let center := c.toRegularPartChart (x, ⟨t, t.2, self_mem_nhdsWithin⟩)
    ∀ C : ℝ,
      (∀ (s : ↥(J ∩ Iio T)), (s : ℝ) ∈ Ioo ((t : ℝ) - Tm) ((t : ℝ) + Tp) →
        ∀ y ∈ riemannianBallOf (g t) x r, curvDerivNorm 0 (g s) y ≤ C) →
      S.RmBoundedOn (S.openParabolicNbhd center r Tm Tp) C := by
  intro F c hIn hcompat t x r Tm Tp S center C hcurv
  apply c.rmBoundedOn_of_curvDerivNorm_le (hJ.inter ordConnected_Iio) hIn hcompat
  intro z hz
  obtain ⟨y, hy, s, hs, hsz⟩ :=
    (mem_openParabolicNbhd_ricciFlowHeatKernelSupportPast hJ hl hf hK hT pole
      hIn hcompat t x r Tm Tp z).mp hz
  exact ⟨(y, s), ⟨s.2, self_mem_nhdsWithin⟩,
    congrArg Subtype.val hsz, hcurv s hs y hy⟩

end Bamler.SmoothFlow
