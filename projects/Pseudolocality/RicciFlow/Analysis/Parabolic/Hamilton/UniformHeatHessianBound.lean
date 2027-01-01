/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.LocalHeatHessianBound
import RicciFlow.Geometry.Comparison.GradientVolumeFactor
import RicciFlow.Analysis.Parabolic.WeightedEnergy.BoundedBochnerBallEnergy
import RicciFlow.Analysis.Integration.Measure.MovingCylinderLintegral
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Local actual heat Hessian bound -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.Energy
open RicciFlow.Geometry.Comparison
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
/-- Uniform coefficient for actual heat Hessian control from a gradient bound.
Its dependencies are only dimension, the displayed geometric bounds and radius. -/
def heatHessianConstant (n : ℕ) (Λ κ θ B S r : ℝ) : ℝ :=
  (geometricMeanValueConstant n Λ (κ * r ^ 2) (θ * r ^ 2)
    ((4 * (n : ℝ) ^ 4 * B + 1) * r ^ 2) / r ^ 2) *
    (4 * (Λ * r⁻¹ ^ 2) + S + 2 * (timeCutoffDerivConstant / (4 * r ^ 2))) *
      (8 * r ^ 2) * Real.sqrt (Λ ^ n) * localGradientVolumeFactor n κ r

/-- The uniform Hessian coefficient is positive for the geometric range. -/
theorem heatHessianConstant_pos (n : ℕ) {Λ κ θ B S r : ℝ}
    (hΛ : 1 ≤ Λ) (hS : 0 ≤ S) (hr : 0 < r) :
    0 < heatHessianConstant n Λ κ θ B S r := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hM := geometricMeanValueConstant_pos n hΛ0 (κ * r ^ 2) (θ * r ^ 2)
    ((4 * (n : ℝ) ^ 4 * B + 1) * r ^ 2)
  have hV := localGradientVolumeFactor_pos n κ r
  have hD := timeCutoffDerivConstant_nonneg
  unfold heatHessianConstant
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual heat Hessian control with a constant independent of the center.
Relative volume comparison cancels the reference volumes without noncollapse. -/
theorem uniform_local_heat_hessian_bound
    (q : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete q)
    (hn : 2 ≤ Module.finrank ℝ E) (g : ℝ → SmoothRiemannianMetric I M)
    {a b d : ℝ} (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a b))
    (o : M) {r Λ κ θ B S G : ℝ}
    (hr : 0 < r) (had : a < d - 8 * r ^ 2) (hdb : d < b)
    (hΛ : 1 ≤ Λ) (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hB : 0 ≤ B) (hS : 0 ≤ S) (hG : 0 ≤ G)
    (hRic : ricciBoundedBelowOn q univ (-κ))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x) t)
    (hbound : ∀ t ∈ Icc (d - 8 * r ^ 2) d, ∀ x ∈ riemannianClosedBallOf q o (4 * r),
      normGradSqFun (g t) (u t) x ≤ G)
    (hRm : ∀ t ∈ Ioo (d - 4 * r ^ 2) d, ∀ x ∈ riemannianBallOf q o (2 * r),
      Real.sqrt (normSq0S (g t) x 4 (metricRm04At (g t) x)) ≤ B)
    (hlower : ∀ t ∈ Icc (d - 8 * r ^ 2) d, ∀ x ∈ riemannianClosedBallOf q o (4 * r),
      ∀ w : TangentSpace I x, q.inner x w w ≤ Λ * (g t).inner x w w)
    (hupper : ∀ t ∈ Icc (d - 8 * r ^ 2) d, ∀ x ∈ riemannianClosedBallOf q o (4 * r),
      ∀ w : TangentSpace I x, (g t).inner x w w ≤ Λ * q.inner x w w)
    (hscalar : ∀ t ∈ Ioo (d - 8 * r ^ 2) d, ∀ x ∈ riemannianClosedBallOf q o (4 * r),
      -S ≤ metricScalarAt (g t) x)
    (hvol : ∀ t ∈ Ioo (d - 4 * r ^ 2) d, ∀ x ∈ riemannianBallOf q o (2 * r),
      |(1 / 2) * traceTimeDerivMetric I g t x| ≤ θ) :
    chartHessFrobeniusSq (g d) (u d) o ≤
      heatHessianConstant (Module.finrank ℝ E) Λ κ θ B S r * G := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M q
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hM := (geometricMeanValueConstant_pos (Module.finrank ℝ E) hΛ0
    (κ * r ^ 2) (θ * r ^ 2) ((4 * (Module.finrank ℝ E : ℝ) ^ 4 * B + 1) * r ^ 2)).le
  have hD := timeCutoffDerivConstant_nonneg
  have hA : 0 ≤ 4 * (Λ * r⁻¹ ^ 2) + S + 2 * (timeCutoffDerivConstant / (4 * r ^ 2)) := by
    positivity
  obtain ⟨hvolpos, hV4⟩ := closed_outer_ball_volume_le_gradient_factor q hc hn hκ hr hRic o
  have hlocal := local_heat_hessian_bound q hc hn g hflow o hr had hdb hΛ hκ hθ hB hS hG
    (fun x _ => hRic x (mem_univ x)) u hu heq hbound hRm hlower hupper hscalar hvol
  dsimp only at hlocal
  apply hlocal.trans
  calc
    _ ≤ (geometricMeanValueConstant (Module.finrank ℝ E) Λ
        (κ * r ^ 2) (θ * r ^ 2) ((4 * (Module.finrank ℝ E : ℝ) ^ 4 * B + 1) * r ^ 2) /
        (r ^ 2 * μ.real (riemannianBallOf q o r))) *
        ((4 * (Λ * r⁻¹ ^ 2) + S + 2 * (timeCutoffDerivConstant / (4 * r ^ 2))) *
          (8 * r ^ 2 * Real.sqrt (Λ ^ Module.finrank ℝ E) * G *
            (localGradientVolumeFactor (Module.finrank ℝ E) κ r *
              μ.real (riemannianBallOf q o r)))) := by
      gcongr
    _ = _ := by
      unfold heatHessianConstant
      have hv0 : μ.real (riemannianBallOf q o r) ≠ 0 := hvolpos.ne'
      field_simp [hr.ne', hv0]

end RicciFlow.Analysis.Parabolic
