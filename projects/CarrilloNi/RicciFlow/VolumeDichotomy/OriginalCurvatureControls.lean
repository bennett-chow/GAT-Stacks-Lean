/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedScalarLimit
import RicciFlow.VolumeDichotomy.ActualRegularChartCurvatureJets

/-! # The original model supplies uniform estimates on the selected ancient limit -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.CheegerGromovCompactness
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Uniform scalar-relative estimates in all regular charts of one ancient limit. -/
def HasRegularCurvatureEstimates {h : ℝ} (F : MetricFlow.{u} (Iio h)) : Prop :=
  ∃ (Cj : ℕ → ℝ) (C : ℝ), (∀ j, 0 < Cj j) ∧ 0 < C ∧
    ∀ (φ : F.RegularChart) (t : ℝ), t ∈ φ.openTimes → ∀ x : φ.Carrier,
      (∀ j : ℕ, curvDerivNorm j (φ.metric t) x ≤
        Cj j * (metricScalarAt (φ.metric t) x)^((1 : ℝ)+(j : ℝ)/2)) ∧
      |deriv (fun s => metricScalarAt (φ.metric s) x) t| ≤ C * (metricScalarAt (φ.metric t) x)^2

/-- Estimates on the selected original limit, with the required moment
comparison derived from the same initial two-sided chart of the model. -/
theorem original_regular_curvature_controls
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
    {m H r R h R₀ : ℝ} (hm : 0 < m) (hfloor : ∀ y, m ≤ metricScalarAt g y)
    (hH : 0 < H) (hsmall : H < m / 4) (hh : 0 < h) (hdepth : h < H / 2)
    (x : ℕ → M) (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor (x n))))
      x (-H) H (by linarith) r R) :
    let z := fun n => x (c.seq n)
    let pos := fun n => hm.trans_le (hfloor (z n))
    let hs : ∀ n, h ≤ metricScalarAt g (z n)/2 := fun n => by linarith [hfloor (z n)]
    ∀ Z : SelectedScalarLimit W (fun y t => κ y t) z pos hh hs R₀
      (fun n C i => W.retainsScalarCurvatureJets n i C (pos n) h),
      HasRegularCurvatureEstimates Z.limit.strictPast := by
  intro z pos hs Z
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let μ := fun y t => (κ y t : Measure M)
  have hprob (y t) : IsProbabilityMeasure (μ y t) := inferInstanceAs (IsProbabilityMeasure (κ y t))
  have hmodel := fixedModelKernelInputs_of_positiveSourceComparison hn μ hprob hcompare
    (kernelDefectTimeMeasurability_of_kernel hn μ κ (fun _ _ _ => rfl))
  apply W.regular_chart_curvature_and_scalar_time_bounds_on_physical_limit
    hdim hzero κ hcompare hreg hexclude hsmooth hh hm (by linarith)
    (fun n => metricScalarAt g (z n))
    (fun n => hfloor (z n)) hs z (hf.comp c.seq_strict.tendsto_atTop)
    (hq.comp c.seq_strict.tendsto_atTop) Z.core Z.buffer Z.domains Z.row _
    _ Z.pole_nash Z.limit
  · filter_upwards [Z.retained,Z.further] with n hr he
    exact ⟨hr.1,hr.2.1,he.2⟩
  · intro t ht
    obtain ⟨V,hV⟩ := c.transported_second_moments_on_window hn hdim μ hmodel hm
      (fun n => hfloor (x n)) hH hsmall hf hq ⟨hh.le,hdepth.le⟩ (sub_nonneg.mpr ht.le)
    exact ⟨V,hV.mono fun n hi => hi t ⟨by linarith,ht⟩⟩

end RicciFlow.VolumeDichotomy
