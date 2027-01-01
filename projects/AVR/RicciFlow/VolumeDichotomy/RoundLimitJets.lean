import RicciFlow.VolumeDichotomy.RankOneCurvatureJets
import RicciFlow.VolumeDichotomy.RoundFlatCurvature

/-! # Scalar-normalized curvature derivatives on a round-flat limit chart -/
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

/-- A realized time-zero convergence chart. Its data consist of metric
convergence on compact sets, the locations of the moving centers, and a
local isometry of the limiting metric to a round two-sphere times two lines. -/
structure SmoothRoundFlatLimitChart (G : ℕ → SmoothRiemannianMetric I M) (x : ℕ → M) where
  limitMetric : SmoothRiemannianMetric I M
  chartCenter : M
  domain : Set E
  domain_open : IsOpen domain
  domain_target : domain ⊆ (extChartAt I chartCenter).target
  gram_converges : ∀ i j : CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts domain
    (fun n => chartGramOnE (G n) chartCenter i j) (chartGramOnE limitMetric chartCenter i j)
  compactSet : Set E
  compact : IsCompact compactSet
  compact_subset : compactSet ⊆ domain
  coordinates : ℕ → E
  center_eq : ∀ n, x n = (extChartAt I chartCenter).symm (coordinates n)
  center_mem : ∀ n, coordinates n ∈ compactSet
  limitPoint : E
  limit_mem : limitPoint ∈ compactSet
  points_converge : Tendsto coordinates atTop (𝓝 limitPoint)
  firstLine : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ
  secondLine : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ
  scale : ℝ
  scale_pos : 0 < scale
  modelMap : M → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) × ℝ
  localDiffeo : IsLocalDiffeomorph I (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ modelMap
  metric_eq : limitMetric =
    localPullMetric (scaleMetric scale scale_pos (roundFlatMetric firstLine secondLine))
      modelMap localDiffeo

/-- A convergent metric chart bounds curvature and forces all its positive
derivative norms to tend to zero at the centers. -/
theorem SmoothRoundFlatLimitChart.curvature_jets {G : ℕ → SmoothRiemannianMetric I M}
    {x : ℕ → M} (c : SmoothRoundFlatLimitChart G x) :
    (∃ B : ℝ, ∀ n, curvDerivNorm 0 (G n) (x n) ≤ B) ∧
      ∀ j : ℕ, Tendsto (fun n => curvDerivNorm (j+1) (G n) (x n)) atTop (𝓝 0) := by
  have hnorm (j : ℕ) : Tendsto (fun n => curvDerivNorm j (G n) (x n)) atTop
      (𝓝 (curvDerivNorm j c.limitMetric ((extChartAt I c.chartCenter).symm c.limitPoint))) := by
    simpa only [c.center_eq] using curvatureDerivativeNorm_tendsto_of_smooth_metric_charts
      G c.limitMetric c.chartCenter c.domain_open c.domain_target c.gram_converges c.compact
      c.compact_subset c.coordinates c.center_mem c.limit_mem c.points_converge j
  obtain ⟨B, hB⟩ := (hnorm 0).bddAbove_range
  refine ⟨⟨B, fun n => hB (Set.mem_range_self n)⟩, ?_⟩
  intro j
  have h := hnorm (j+1)
  rwa [c.metric_eq, curvDerivNorm_local_roundFlat_eq_zero] at h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- Any smooth pointed metric limit realized by a local isometry to a scaled
round two-sphere times a flat plane gives the scalar-normalized derivative
conclusion at the actual original points, simultaneously for every positive order. -/
theorem scalar_normalized_curvature_jets_of_roundFlat_chart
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
    (g₁ g₂ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ) (c : ℝ) (hc : 0 < c)
    (ψ : M → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) × ℝ)
    (hψ : IsLocalDiffeomorph I (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ ψ)
    (hmodel : g₀ = localPullMetric (scaleMetric c hc (roundFlatMetric g₁ g₂)) ψ hψ)
    (a : ℕ) (ha : 1 ≤ a) :
    Tendsto (fun n =>
      (metricScalarAt (g n) (φ n ((extChartAt I p).symm (z n))))^(-(1 : ℝ)-(a : ℝ)/2) *
        curvDerivNorm a (g n) (φ n ((extChartAt I p).symm (z n)))) atTop (𝓝 0) := by
  let y (i : ℕ) := φ i ((extChartAt I p).symm (z i))
  let q (i : ℕ) := metricScalarAt (g i) (y i)
  let G (i : ℕ) := localPullMetric (scaleMetric (q i) (hQ i) (g i)) (φ i) (hφ i)
  have ht := curvatureDerivativeNorm_tendsto_of_smooth_metric_charts G g₀ p
    hW hWt hgram hK hKW z hzK hz₀ hz a
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ha
  have hzero : curvDerivNorm a g₀ ((extChartAt I p).symm z₀) = 0 := by
    rw [hmodel, show a = j + 1 by omega]
    exact curvDerivNorm_local_roundFlat_eq_zero g₁ g₂ c hc ψ hψ j _
  rw [hzero] at ht
  convert ht using 1
  funext i
  simp only [G, curvDerivNorm_localPullMetric, curvatureDerivativeNorm_scale_rpow, q, y]

end RicciFlow.VolumeDichotomy
