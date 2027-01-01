/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeCompactConcentration
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeCompactIntegral
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryEuclideanHeatConcentration

/-! # Probability and the terminal Dirac trace of the true native kernel limit -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The shrinking-ball factor is uniform over all positive rescaled ages;
only the discarded original-scale prefix depends on the age. -/
theorem RegularNativeKernelBlowupLimit.compact_concentration
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic)
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    (B : RegularNativeKernelBlowupLimit φ p t r)
    {c d : ℝ} (hc : c ∈ φ.times) (hd : d ∈ φ.times)
    (hct : c < (t : ℝ)) (htd : (t : ℝ) < d)
    (hr : ∀ n, 0 < r n) (hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ : ℝ, 0 < σ →
      1 - ENNReal.ofReal ε ≤
        ∫⁻ x in Metric.closedBall (0 : φ.Coord) (D * Real.sqrt σ),
          ENNReal.ofReal (B.kernelLimit σ x *
            Real.sqrt (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p).det) := by
  have htimes : φ.times ∈ 𝓝 (t : ℝ) := by
    apply mem_of_superset (Ioo_mem_nhds hct htd)
    intro v hv
    exact φ.ordConnected_times.out hc hd ⟨hv.1.le,hv.2.le⟩
  have ht : (t : ℝ) ∈ φ.openTimes := ⟨t.2,mem_nhdsWithin_of_mem_nhds htimes⟩
  obtain ⟨D,hD,hcon⟩ := regularNativeKernelBlowup_compact_concentration
    hI hIl hH hai φ p t ht r hr hlim hε
  refine ⟨D,hD,?_⟩
  intro σ hσ
  exact ge_of_tendsto (B.compact_weighted_mass_tendsto hI hIl hc hd hct htd hr hlim hσ
    (D * Real.sqrt σ)) (B.strictMono.tendsto_atTop.eventually (hcon σ hσ))

/-- Probability and the terminal Dirac trace are derived from the actual
transition rows, local volume convergence and native shrinking-ball
concentration. There is no supplied mass, Dirac or variance premise. -/
theorem RegularNativeKernelBlowupLimit.exists_probability_rows_and_dirac_trace
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic)
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    (B : RegularNativeKernelBlowupLimit φ p t r)
    {c d : ℝ} (hc : c ∈ φ.times) (hd : d ∈ φ.times)
    (hct : c < (t : ℝ)) (htd : (t : ℝ) < d)
    (hr : ∀ n, 0 < r n) (hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0)) :
    ∃ ν : ℝ → ProbabilityMeasure φ.Coord,
      (∀ σ : ℝ, 0 < σ → (ν σ : Measure φ.Coord) =
        volume.withDensity (fun x => ENNReal.ofReal (B.kernelLimit σ x *
          Real.sqrt (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p).det))) ∧
      Tendsto ν (𝓝[>] (0 : ℝ))
        (𝓝 (⟨Measure.dirac (0 : φ.Coord),Measure.dirac.isProbabilityMeasure⟩ :
          ProbabilityMeasure φ.Coord)) := by
  let μ : ℝ → Measure φ.Coord := fun σ => volume.withDensity
    (fun x => ENNReal.ofReal (B.kernelLimit σ x *
      Real.sqrt (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p).det))
  apply exists_probability_rows_of_subprobability_shrinking_concentration μ 0
  · intro σ hσ
    dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact B.lintegral_weighted_le_one hI hIl hc hd hct htd hr hlim hσ
  · intro ε hε
    obtain ⟨D,hD,hcon⟩ := B.compact_concentration hI hIl hH hai hc hd hct htd hr hlim hε
    refine ⟨2 * D,by positivity,?_⟩
    intro σ hσ
    have hsub : Metric.closedBall (0 : φ.Coord) (D * Real.sqrt σ) ⊆
        Metric.ball 0 ((2 * D) * Real.sqrt σ) :=
      Metric.closedBall_subset_ball (by nlinarith [Real.sqrt_pos.mpr hσ])
    have hm := (hcon σ hσ).trans (lintegral_mono_set hsub)
    simpa only [μ,withDensity_apply _ Metric.isOpen_ball.measurableSet] using hm

end RicciFlow.VolumeDichotomy.Closing
