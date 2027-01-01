import RicciFlow.CheegerNaber2015.FourManifold.RadialCharts.DensityLimit
import RicciFlow.CheegerNaber2015.FourManifold.RadialCharts.Test

/-! Compactly supported signed functions in varying harmonic charts converge as
integrals against the Riemannian volume of their actual coefficient limit. -/
noncomputable section
open Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Integral.Measure DifferentialGeometry.Geometry Tensor.Coordinates
variable {n : ℕ} {r m L : ℝ}
variable {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace (Coordinates n) (X i)]
  [∀ i, IsManifold (𝓡 n) ∞ (X i)] [∀ i, T2Space (X i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (X i)} {o : ∀ i, X i}
  {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (X i)}
  {h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)} {σ : ℕ → ℕ}
  {G : C(coordinateBall n r, MetricCoefficients n)}
local notation "E" => Coordinates n

def limitVolumeDensity (G : C(coordinateBall n r, MetricCoefficients n)) : E → ℝ :=
  parameterScalar (fun z => coefficientJacobian (G z))

def limitTestLaplacian (G : C(coordinateBall n r, MetricCoefficients n)) (u : E → ℝ)
    (x : E) : ℝ :=
  ∑ i : ModelIndex n, ∑ j : ModelIndex n, limitInverseEntry G i j x * partialDeriv i
    (partialDeriv j u) x

/-- Pointwise bounded convergence is sufficient for the varying signed integrals because the
density with respect to the common Lebesgue measure is bounded by the ellipticity constant. -/
theorem IsSobolevChartLimit.tendsto_density_integral (H : IsSobolevChartLimit h σ G)
    {K : Set E} (hK : IsCompact K) (hKr : K ⊆ ball 0 r) {F : ℕ → E → ℝ} {f b : E → ℝ}
    (hF : ∀ i, ContinuousOn (F i) K) (hb : ContinuousOn b K)
    (hbd : ∀ i x, x ∈ K → |F i x| ≤ b x)
    (hpt : ∀ x ∈ K, Tendsto (fun i => F i x) atTop (𝓝 (f x))) :
    Tendsto (fun i => ∫ z in K, parameterVolumeDensity (g (σ i)) (φ (σ i)) z * F i z)
      atTop (𝓝 (∫ z in K, limitVolumeDensity G z * f z)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => L^n * b z)
  · exact fun i => (((h (σ i)).chart.continuousOn_parameterVolumeDensity.mono hKr).mul
      (hF i)).aestronglyMeasurable hK.measurableSet
  · exact (continuousOn_const.mul hb).integrableOn_compact hK
  · intro i
    filter_upwards [ae_restrict_mem (μ := volume) hK.measurableSet] with x hx
    have hd := (h (σ i)).parameterVolumeDensity_bounds (hKr hx)
    have h0 : 0 ≤ parameterVolumeDensity (g (σ i)) (φ (σ i)) x := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul hd.2 (hbd i x hx) (abs_nonneg _) (h0.trans hd.2)
  · filter_upwards [ae_restrict_mem (μ := volume) hK.measurableSet] with x hx
    let z : coordinateBall n r := ⟨x,hKr hx⟩
    have hh := H.tendsto_density z
    change Tendsto _ _ (𝓝 (parameterScalar _ (z : E) * f x))
    rw [parameterScalar_apply]
    exact hh.mul (hpt x hx)

private theorem cont_second {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (i j : ModelIndex n) :
    ContinuousOn (partialDeriv i (partialDeriv j u)) (ball 0 r) :=
  (contDiffOn_partialDeriv isOpen_ball (contDiffOn_partialDeriv isOpen_ball hu.contDiffOn j) i)
    |>.continuousOn

/-- The weighted trace of the test Hessian converges against the chart measures for bounded
pointwise-converging weights. The second derivatives always belong to the fixed smooth test. -/
theorem IsSobolevChartLimit.tendsto_weighted_test_integral (H : IsSobolevChartLimit h σ G)
    {K : Set E} (hK : IsCompact K) (hKr : K ⊆ ball 0 r) {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    {W : ℕ → E → ℝ} {w : E → ℝ} {D : ℝ} (hD : 0 ≤ D) (hW : ∀ i, ContinuousOn (W i) K)
    (hB : ∀ i x, x ∈ K → |W i x| ≤ D)
    (hw : ∀ x ∈ K, Tendsto (fun i => W i x) atTop (𝓝 (w x))) :
    Tendsto (fun i => ∫ z in K, parameterVolumeDensity (g (σ i)) (φ (σ i)) z *
      (W i z * (h (σ i)).chart.parameterTestLaplacian u z)) atTop
      (𝓝 (∫ z in K, limitVolumeDensity G z * (w z * limitTestLaplacian G u z))) := by
  let A := coordinateInverseBound n m
  let b x := ∑ a : ModelIndex n, ∑ j : ModelIndex n, A * |partialDeriv a (partialDeriv j u) x|
  apply H.tendsto_density_integral hK hKr (b := fun x => D * b x)
  · intro i
    exact (hW i).mul (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun j _ =>
      (((contDiffOn_parameterScalar ((h (σ i)).chart.contMDiff_inverseEntry a j)).continuousOn.mono
        hKr).mul ((cont_second hu a j).mono hKr)))
  · exact continuousOn_const.mul (continuousOn_finsetSum _ fun a _ =>
      continuousOn_finsetSum _ fun j _ =>
        continuousOn_const.mul ((cont_second hu a j).mono hKr).abs)
  · intro i x hx
    rw [abs_mul]
    apply mul_le_mul (hB i x hx) _ (abs_nonneg _) hD
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro a _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    let z : coordinateBall n r := ⟨x,hKr hx⟩
    change |parameterScalar _ (z : E)| ≤ A
    rw [parameterScalar_apply, IsChart.inverseEntry, (h (σ i)).chart.inner_grad_linearCoordinate]
    exact (h (σ i)).chart.chartInvGram_bound (h (σ i)).ellipticity z a j
  · intro x hx
    exact (hw x hx).mul (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun j _ =>
      ((tendsto_chartEntries_at h H.locallyUniform (hKr hx) a j).2.mul_const _))

end DifferentialGeometry.HarmonicRadius
