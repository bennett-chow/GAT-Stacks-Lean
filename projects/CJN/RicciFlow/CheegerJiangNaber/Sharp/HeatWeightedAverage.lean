/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.HeatPotential
import RicciFlow.Geometry.Operator.JetRegularity
import RicciFlow.MeasureTheory.WeightedAverage
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! Transfer the full sharp Poisson energy from the heat distribution to an
actual normalized Riemannian ball average. Spatial integrability and positive
finite ball volume are derived from the geometric data. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers
open RicciFlow.Geometry.Operator RicciFlow.MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A lower heat-density bound on an inner-cutoff ball controls its genuine
normalized sharp-energy average by the cutoff heat integral. -/
theorem EntropyCutoff.average_sharpPoissonEnergy_le_heatIntegral
    {p : M} {δ Ccut : ℝ} (A : EntropyCutoff g p δ Ccut) (K : PositiveHeatKernel g)
    (hg : RiemannianMetricComplete g) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {s R L : ℝ} (hs : 0 < s) (hR : 0 < R) (hL : 0 < L) (x z : M)
    (hinner : riemannianBallOf g z R ⊆ riemannianBallOf g p δ⁻¹)
    (hlower : ∀ y ∈ riemannianBallOf g z R, L ≤ K.density s x y) :
    let μ := riemannianVolumeMeasure I M g
    (∫ y, sharpPoissonEnergy g (Module.finrank ℝ E) δ h y
      ∂μ[|riemannianBallOf g z R]) ≤
      (L * μ.real (riemannianBallOf g z R))⁻¹ *
        ∫ y, sharpPoissonEnergy g (Module.finrank ℝ E) δ h y * A.value y
          ∂kernelMeasure g K.density s x := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let F := sharpPoissonEnergy g (Module.finrank ℝ E) δ h
  let w := fun y => A.value y * K.density s x y
  have hFc : Continuous F :=
    continuous_correctedHessianEnergy g 2 (((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2) hh
  have hS : MeasurableSet (riemannianBallOf g z R) :=
    (isOpen_lt (continuous_riemannianEDist g z) continuous_const).measurableSet
  obtain ⟨hS0, hSfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg z hR
  have hFi : IntegrableOn F (riemannianBallOf g z R) μ :=
    (hFc.continuousOn.integrableOn_compact (hg.closedEBall_isCompact z R)).mono_set
      (fun y hy => (show riemannianEDistOf g z y < ENNReal.ofReal R from hy).le)
  have hFwi : Integrable (fun y => F y * w y) μ :=
    (hFc.mul (A.smooth.continuous.mul (K.spatial_smooth s hs x).continuous))
      |>.integrable_of_hasCompactSupport A.compact_support.mul_right.mul_left
  have hF0 (y : M) : 0 ≤ F y := sharpPoissonEnergy_nonneg g
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)) δ hRic h y
  have hw0 (y : M) : 0 ≤ w y := mul_nonneg (A.nonneg y) (K.positive s hs x y).le
  have hl (y : M) (hy : y ∈ riemannianBallOf g z R) : L ≤ w y := by
    dsimp only [w]
    rw [A.equals_one y (hinner hy), one_mul]
    exact hlower y hy
  have he := integral_cond_le_weightedIntegral μ hS hS0 hSfin hFi hFwi hF0 hw0 hL hl
  change _ ≤ _
  rw [K.integral_kernelMeasure hs x]
  convert he using 1
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by dsimp only [F, w]; ring)

end CheegerJiangNaber
