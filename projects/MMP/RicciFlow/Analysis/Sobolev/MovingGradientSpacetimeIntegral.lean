/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.MovingVectorGradientSpacetime
import RicciFlow.Analysis.Sobolev.VectorWeightedEnergyLimit

/-! # Actual weighted spatial integrals of the spacetime gradient density -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.TensorMetric DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Identify weighted energy with the actual moving-volume integral of the density. -/
theorem vectorGradientSpacetime_weighted_integral
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B C' B' : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hconn : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hb' : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C')
    (hconn' : ∀ t ∈ K, VectorConnectionBound q (g t) B')
    {A : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → K)
    (u : Ω → TensorH1Compl q 1 0)
    (G : Lp ℝ 2 (μ.prod (riemannianVolumeMeasure I M q)))
    (hG : vectorMetricFamilyGradientSpacetimeContract q g hb hconn A μ τ u G)
    (φ : ℝ → M → ℝ) (hφ : ∀ t ∈ K, ContMDiff I 𝓘(ℝ) ∞ (φ t))
    (Cφ : ℝ) (hCφ : 0 ≤ Cφ) (hφb : ∀ t ∈ K, ∀ x, |φ t x| ≤ Cφ) :
    let F := vectorMetricFamilyWeightedEnergy q g hb' hconn' φ hφ Cφ hCφ hφb
    ∀ᵐ r ∂μ,
      Integrable (fun x => φ (τ r) x * G (r, x) ^ 2)
        (riemannianVolumeMeasure I M (g (τ r))) ∧
      F (τ r) (u r) (u r) =
        ∫ x, φ (τ r) x * G (r, x) ^ 2 ∂riemannianVolumeMeasure I M (g (τ r)) := by
  dsimp only
  filter_upwards [hG.2.1] with r hr
  have he := hr.2
  rw [vectorH1MetricEquiv_independent q (g (τ r))
    (hb (τ r) (τ r).property) (hb' (τ r) (τ r).property)
    (hconn (τ r) (τ r).property) (hconn' (τ r) (τ r).property)] at he
  have hw := (TensorPhysicalNorm.exists_unique_physical_tensor11_norm
    (g (τ r))).choose_spec.1.2.2.2 (φ (τ r)) (hφ (τ r) (τ r).property)
    Cφ hCφ (hφb (τ r) (τ r).property)
    (tensorCovGradL2Compl (g (τ r)) 1 0
      (vectorH1MetricEquiv q (g (τ r)) (hb' (τ r) (τ r).property)
        (hconn' (τ r) (τ r).property) (u r)))
  have hi := hw.2.1
  refine ⟨hi.congr ?_, ?_⟩
  · filter_upwards [he] with x hx
    rw [hx]
  · change ⟪tensor11L2Mul (g (τ r)) (φ (τ r)) (hφ (τ r) (τ r).property)
      Cφ hCφ (hφb (τ r) (τ r).property)
      (tensorCovGradL2Compl (g (τ r)) 1 0
        (vectorH1MetricEquiv q (g (τ r)) (hb' (τ r) (τ r).property)
          (hconn' (τ r) (τ r).property) (u r))),
      tensorCovGradL2Compl (g (τ r)) 1 0
        (vectorH1MetricEquiv q (g (τ r)) (hb' (τ r) (τ r).property)
          (hconn' (τ r) (τ r).property) (u r))⟫_ℝ = _
    rw [hw.2.2]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
