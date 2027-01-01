/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.NonnegativeHarmonicHarnack
import RicciFlow.Geometry.Integration.BallVolume
import RicciFlow.Analysis.Parabolic.Moser.BallVolumeNormalization
import RicciFlow.Analysis.Elliptic.GradientOscillation
import RicciFlow.Analysis.Elliptic.ChengYauConstant
import RicciFlow.Analysis.Elliptic.LowerSupportChengYau

/-! # Nonnegative local harmonic functions -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis.CutoffProfile
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Elliptic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrating the actual local Harnack estimate gives an actual volume-normalized
mean-value bound. Ball volume positivity, finiteness and integrability are derived. -/
theorem local_nonnegative_harmonic_mean_value
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (o : M) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (2 * r)))
    (hnonneg : ∀ y ∈ riemannianBallOf g o (2 * r), 0 ≤ u y)
    (hharm : ∀ y ∈ riemannianBallOf g o (2 * r), laplacian (LeviCivita g) g u y = 0)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (x : M) (hx : x ∈ riemannianClosedBallOf g o (r / 2)) : u x ≤
    Real.exp (localHarmonicGradientConstant (Module.finrank ℝ E) *
      (1 + r * Real.sqrt κ)) /
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (r / 2)) *
      ∫ y in riemannianBallOf g o (r / 2), u y ∂riemannianVolumeMeasure I M g := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g o (r / 2)
  let V := μ.real U
  let K := Real.exp (localHarmonicGradientConstant (Module.finrank ℝ E) *
    (1 + r * Real.sqrt κ))
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hcompact : IsCompact (riemannianClosedBallOf g o (r / 2)) :=
    hc.closedEBall_isCompact o (r / 2)
  have hsub : riemannianClosedBallOf g o (r / 2) ⊆ riemannianBallOf g o (2 * r) := by
    intro y hy
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 2 * r)).mpr
      (by linarith : r / 2 < 2 * r))
  have hclosed : U ⊆ riemannianClosedBallOf g o (r / 2) := by
    intro y hy
    change riemannianEDistOf g o y ≤ ENNReal.ofReal (r / 2)
    exact le_of_lt hy
  have huI : IntegrableOn u U μ :=
    ((hu.continuousOn.mono hsub).integrableOn_compact hcompact).mono_set hclosed
  have hfinite : μ U ≠ ⊤ :=
    RicciFlow.Geometry.Integration.riemannianBall_volume_ne_top g hc o (r / 2)
  have hV : 0 < V :=
    RicciFlow.Analysis.Parabolic.riemannian_ball_volume_pos_of_compact_enclosure
      g o (by positivity : 0 < r / 2) le_rfl hcompact
  have hbound : ∀ y ∈ U, u x ≤ K * u y := by
    intro y hy
    exact local_nonnegative_harmonic_harnack g hc hn hκ hr o hu hnonneg hharm hRic
      x y hx (hclosed hy)
  have hh : (∫ _ in U, u x ∂μ) ≤ ∫ y in U, K * u y ∂μ :=
    integral_mono_ae (integrableOn_const hfinite) (huI.const_mul K)
      (by filter_upwards [ae_restrict_mem (isOpen_lt
        (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g o)
        continuous_const).measurableSet] with y hy; exact hbound y hy)
  have hmul : V * u x ≤ K * ∫ y in U, u y ∂μ := by
    simpa only [integral_const, Measure.restrict_apply_univ, smul_eq_mul,
      integral_const_mul, V, Measure.real] using hh
  have hdiv := (le_div_iff₀ hV).mpr (by simpa only [mul_comm] using hmul)
  calc
    u x ≤ (K * ∫ y in U, u y ∂μ) / V := by simpa only [mul_comm] using hdiv
    _ = _ := by ring

end RicciFlow.Analysis.Elliptic
