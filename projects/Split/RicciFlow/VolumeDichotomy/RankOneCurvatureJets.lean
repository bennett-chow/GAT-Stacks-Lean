import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialCurvatureJetContinuity
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ChartConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling

/-! Curvature jets in smooth pointed metric limits.

Smooth chart convergence of the metric implies convergence of every actual
covariant curvature derivative norm at moving points. Parallel curvature of the
limit kills all positive orders. Local pullback and genuine metric rescaling
then give the scalar-normalized derivative convergence of Proposition 2.2.
The module does not construct the pointed limit or assert that rank at one
point alone makes its curvature parallel.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

/-- All-order metric-to-curvature continuity, at moving points in a common
compact coordinate set. Only metric convergence is assumed. -/
theorem curvatureDerivativeNorm_tendsto_of_smooth_metric_charts
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (g n) p i j) (chartGramOnE g₀ p i j))
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W)
    (z : ℕ → E) (hzK : ∀ n, z n ∈ K) {z₀ : E} (hz₀ : z₀ ∈ K)
    (hz : Tendsto z atTop (𝓝 z₀)) (a : ℕ) :
    Tendsto (fun n => curvDerivNorm a (g n) ((extChartAt I p).symm (z n))) atTop
      (𝓝 (curvDerivNorm a g₀ ((extChartAt I p).symm z₀))) := by
  let D := RealTimeInterval.univ 0
  let S (n : ℕ) : SolutionOn (I := I) (M := M) D := { base := { metric := fun _ => g n } }
  let S₀ : SolutionOn (I := I) (M := M) D := { base := { metric := fun _ => g₀ } }
  let A n := nablaKRm04Field (S n) 0 a
  let A₀ := nablaKRm04Field S₀ 0 a
  have hjets := Perelman.KappaSolutions.spatial_curvature_jets_mapCInf_of_gram
    S S₀ (fun _ => 0) 0 p hW hWt hgram a
  have hcomp (slots : Fin (4+a) → CoordinateIdx (𝕜 := ℝ) E) :=
    mapCInf_apply hW hjets
      (fun n => contDiffOn_pi.mpr (fun v =>
        tensor_field_chart_components_contDiffOn (A n) p hWt v))
      (contDiffOn_pi.mpr (fun v =>
        tensor_field_chart_components_contDiffOn A₀ p hWt v)) slots
  have hn := tensor_norm_tendsto_of_smooth_chart_convergence g g₀ A A₀ p
    hW hWt hgram hcomp hK hKW z hzK hz₀ hz
  change Tendsto (fun n => Real.sqrt (curvDerivNormSq a (g n)
    ((extChartAt I p).symm (z n)))) atTop
    (𝓝 (Real.sqrt (curvDerivNormSq a g₀ ((extChartAt I p).symm z₀))))
  change Tendsto (fun n => Real.sqrt (nablaKRm04NormSqIntrinsic (S n) a 0
    ((extChartAt I p).symm (z n)))) atTop
    (𝓝 (Real.sqrt (nablaKRm04NormSqIntrinsic S₀ a 0
      ((extChartAt I p).symm z₀)))) at hn
  simpa only [← curvNormSq_eq] using hn

omit [CompleteSpace E] [I.Boundaryless]
  [BoundarylessManifold I M] in
/-- Parallel curvature is a first-order tensor identity on the limit manifold;
its positive-order consequences are proved by covariant differentiation. -/
theorem curvatureDerivative_eq_zero_of_parallel_curvature
    (g : SmoothRiemannianMetric I M) (hparallel : curvCovDeriv g 1 = 0)
    (a : ℕ) (ha : 1 ≤ a) : curvCovDeriv g a = 0 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  clear ha
  induction b with
  | zero => simpa using hparallel
  | succ b ih =>
    rw [show 1+(b+1) = (1+b)+1 by omega, curvCovDeriv_succ, ih,
      curvStep_eq_covStep, covStep_zero]

omit [CompleteSpace E] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem curvatureDerivativeNorm_eq_zero_of_parallel_curvature
    (g : SmoothRiemannianMetric I M) (hparallel : curvCovDeriv g 1 = 0)
    (a : ℕ) (ha : 1 ≤ a) (x : M) : curvDerivNorm a g x = 0 := by
  unfold curvDerivNorm curvDerivNormSq
  rw [curvatureDerivative_eq_zero_of_parallel_curvature g hparallel a ha]
  have hn := (DifferentialGeometry.Tensor0SBundle.normSq0S_eq_zero_iff g x (a+4) 0).2 rfl
  simp only [ContMDiffSection.coe_zero, Pi.zero_apply, hn, Real.sqrt_zero]

theorem curvatureDerivativeNorm_tendsto_zero_of_parallel_limit
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (g n) p i j) (chartGramOnE g₀ p i j))
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W)
    (z : ℕ → E) (hzK : ∀ n, z n ∈ K) {z₀ : E} (hz₀ : z₀ ∈ K)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hparallel : curvCovDeriv g₀ 1 = 0) (a : ℕ) (ha : 1 ≤ a) :
    Tendsto (fun n => curvDerivNorm a (g n) ((extChartAt I p).symm (z n)))
      atTop (𝓝 0) := by
  have h := curvatureDerivativeNorm_tendsto_of_smooth_metric_charts g g₀ p
    hW hWt hgram hK hKW z hzK hz₀ hz a
  rwa [curvatureDerivativeNorm_eq_zero_of_parallel_curvature g₀ hparallel a ha] at h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- Exact rescaling of an intrinsic curvature derivative norm. -/
theorem curvatureDerivativeNorm_scale_rpow
    (g : SmoothRiemannianMetric J N) (q : ℝ) (hq : 0 < q) (a : ℕ) (x : N) :
    curvDerivNorm a (scaleMetric q hq g) x =
      q ^ (-(1 : ℝ) - (a : ℝ)/2) * curvDerivNorm a g x := by
  rw [curvDerivNorm_scaleMetric]
  have hden : q * Real.sqrt q ^ a = q^((1 : ℝ)+(a : ℝ)/2) := by
    rw [Real.rpow_add hq, Real.rpow_one, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    congr 1
    ring_nf
  rw [hden, show -(1 : ℝ)-(a : ℝ)/2 = -(1+(a : ℝ)/2) by ring,
    Real.rpow_neg hq.le]
  ring

/-- Smooth pointed convergence of genuine rescaled local pullbacks to a
parallel-curvature limit gives normalized jets of every positive order.
The points in the original manifold are the actual images of the moving
points in the convergence chart. -/
theorem rescaled_curvatureDerivativeNorm_tendsto_zero
    (g : ℕ → SmoothRiemannianMetric J N) (q : ℕ → ℝ) (hq : ∀ n, 0 < q n)
    (φ : ℕ → M → N) (hφ : ∀ n, IsLocalDiffeomorph I J ∞ (φ n))
    (g₀ : SmoothRiemannianMetric I M) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (localPullMetric (scaleMetric (q n) (hq n) (g n))
        (φ n) (hφ n)) p i j) (chartGramOnE g₀ p i j))
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W)
    (z : ℕ → E) (hzK : ∀ n, z n ∈ K) {z₀ : E} (hz₀ : z₀ ∈ K)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hparallel : curvCovDeriv g₀ 1 = 0) (a : ℕ) (ha : 1 ≤ a) :
    Tendsto (fun n => (q n)^(-(1 : ℝ)-(a : ℝ)/2) *
      curvDerivNorm a (g n) (φ n ((extChartAt I p).symm (z n)))) atTop (𝓝 0) := by
  have h := curvatureDerivativeNorm_tendsto_zero_of_parallel_limit
    (fun n => localPullMetric (scaleMetric (q n) (hq n) (g n)) (φ n) (hφ n))
    g₀ p hW hWt hgram hK hKW z hzK hz₀ hz hparallel a ha
  convert h using 1
  funext n
  rw [curvDerivNorm_localPullMetric, curvatureDerivativeNorm_scale_rpow]

/-- Scalar normalization is tied to the original metrics and centers, rather
than supplied as an unrelated scale. This is the positive-order jet conclusion
of Proposition 2.2 once its locally symmetric pointed limit is constructed. -/
theorem scalar_normalized_curvatureDerivativeNorm_tendsto_zero
    (g : ℕ → SmoothRiemannianMetric J N)
    (φ : ℕ → M → N) (hφ : ∀ n, IsLocalDiffeomorph I J ∞ (φ n))
    (p : M) (z : ℕ → E)
    (hQ : ∀ n, 0 < metricScalarAt (g n) (φ n ((extChartAt I p).symm (z n))))
    (g₀ : SmoothRiemannianMetric I M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => chartGramOnE (localPullMetric
        (scaleMetric (metricScalarAt (g n) (φ n ((extChartAt I p).symm (z n))))
          (hQ n) (g n)) (φ n) (hφ n)) p i j) (chartGramOnE g₀ p i j))
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W)
    (hzK : ∀ n, z n ∈ K) {z₀ : E} (hz₀ : z₀ ∈ K)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hparallel : curvCovDeriv g₀ 1 = 0) (a : ℕ) (ha : 1 ≤ a) :
    Tendsto (fun n =>
      (metricScalarAt (g n) (φ n ((extChartAt I p).symm (z n))))^(-(1 : ℝ)-(a : ℝ)/2) *
        curvDerivNorm a (g n) (φ n ((extChartAt I p).symm (z n)))) atTop (𝓝 0) :=
  rescaled_curvatureDerivativeNorm_tendsto_zero g _ hQ φ hφ g₀ p hW hWt hgram
    hK hKW z hzK hz₀ hz hparallel a ha

end RicciFlow.VolumeDichotomy
