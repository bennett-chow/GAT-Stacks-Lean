/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.LocalGradientBound
import RicciFlow.Geometry.Comparison.GradientVolumeFactor

/-! # Uniform preliminary gradient control without noncollapse -/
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
/-- The coefficient in the preliminary gradient bound depends only on the
geometric and potential bounds and the original cylinder radius. -/
def preliminaryGradientConstant (n : ℕ) (Λ κ θ K Q G r : ℝ) : ℝ :=
  (geometricMeanValueConstant n Λ (κ * r ^ 2) (θ * r ^ 2)
      ((2 * K + 2 * Q + 1) * r ^ 2) / r ^ 2) *
    (Real.exp (16 * (Q + θ) * r ^ 2) * (Λ + timeCutoffDerivConstant / 4) *
      32 * Real.sqrt (Λ ^ n) + 4 * G * r ^ 2 * Real.sqrt (Λ ^ n)) *
        localGradientVolumeFactor n κ r

theorem preliminaryGradientConstant_pos (n : ℕ) {Λ κ θ K Q G r : ℝ}
    (hΛ : 1 ≤ Λ) (hG : 0 ≤ G) (hr : 0 < r) :
    0 < preliminaryGradientConstant n Λ κ θ K Q G r := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hM := geometricMeanValueConstant_pos n hΛ0 (κ * r ^ 2) (θ * r ^ 2)
    ((2 * K + 2 * Q + 1) * r ^ 2)
  have hD := localGradientVolumeFactor_pos n κ r
  have ht := timeCutoffDerivConstant_nonneg
  unfold preliminaryGradientConstant
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The preliminary pointwise gradient estimate is uniform in the spatial
center, with no injectivity or noncollapse assumption. The coefficient is explicit
and independent of the solution amplitude. -/
theorem uniform_potential_gradient_bound
    (q : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete q)
    (hn : 2 ≤ Module.finrank ℝ E) (g : ℝ → SmoothRiemannianMetric I M)
    {r b Λ κ θ K Q G A : ℝ}
    (hr : 0 < r) (hΛ : 1 ≤ Λ)
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hG : 0 ≤ G) (hA : 0 < A)
    (hRic : ricciBoundedBelowOn q univ (-κ))
    (hg : LocallySmoothOn g (Icc (b - 8 * r ^ 2) b))
    (u v : ℝ → M → ℝ) (S : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc (b - 8 * r ^ 2) b ×ˢ univ))
    (hv : ∀ t ∈ Ioo (b - 8 * r ^ 2) b, MDifferentiable I 𝓘(ℝ, ℝ) (v t))
    (hmetric : ∀ t ∈ Ioo (b - 8 * r ^ 2) b,
      ∀ x, ∀ V W : TangentSpace I x,
      HasDerivAt (fun s => (g s).inner x V W) (-2 * S t x (vec2 V W)) t)
    (heq : ∀ t ∈ Ioo (b - 8 * r ^ 2) b, ∀ x,
      HasDerivAt (fun s => u s x)
        (laplacian (metricCov (g t)) (g t) (u t) x - v t x * u t x) t)
    (hpos : ∀ t ∈ Icc (b - 8 * r ^ 2) b, ∀ x, 0 ≤ u t x)
    (hbound : ∀ t ∈ Icc (b - 8 * r ^ 2) b,
      ∀ x, u t x ≤ A)
    (hcurv : ∀ t ∈ Ioo (b - 8 * r ^ 2) b,
      ∀ x,
      ∀ w : TangentSpace I x, S t x (vec2 w w) - metricRicciAt (g t) x (vec2 w w) ≤
        K * (g t).inner x w w)
    (hvlower : ∀ t ∈ Ioo (b - 8 * r ^ 2) b,
      ∀ x, -Q ≤ v t x)
    (hvgrad : ∀ t ∈ Ioo (b - 8 * r ^ 2) b,
      ∀ x,
      (g t).inner x (gradientFun (g t) (v t) x) (gradientFun (g t) (v t) x) ≤ G)
    (hlower : ∀ t ∈ Icc (b - 8 * r ^ 2) b, ∀ x,
      ∀ w : TangentSpace I x, q.inner x w w ≤ Λ * (g t).inner x w w)
    (hupper : ∀ t ∈ Icc (b - 8 * r ^ 2) b, ∀ x,
      ∀ w : TangentSpace I x, (g t).inner x w w ≤ Λ * q.inner x w w)
    (hvol : ∀ t ∈ Ioo (b - 8 * r ^ 2) b, ∀ x,
      |(1 / 2) * traceTimeDerivMetric I g t x| ≤ θ) :
    ∀ x : M, (g b).inner x (gradientFun (g b) (u b) x) (gradientFun (g b) (u b) x) ≤
      preliminaryGradientConstant (Module.finrank ℝ E) Λ κ θ K Q G r * A ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M q
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have ht := timeCutoffDerivConstant_nonneg
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hM := (geometricMeanValueConstant_pos (Module.finrank ℝ E) hΛ0
    (κ * r ^ 2) (θ * r ^ 2) ((2 * K + 2 * Q + 1) * r ^ 2)).le
  intro o
  obtain ⟨hvolpos, hV4⟩ := closed_outer_ball_volume_le_gradient_factor q hc hn hκ hr hRic o
  have hV2 : μ.real (riemannianClosedBallOf q o (2 * r)) ≤
      localGradientVolumeFactor (Module.finrank ℝ E) κ r * μ.real (riemannianBallOf q o r) := by
    have hsub : riemannianClosedBallOf q o (2 * r) ⊆ riemannianClosedBallOf q o (4 * r) :=
      fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hh := ENNReal.toReal_mono
      ((hc.closedEBall_isCompact o (4 * r)).measure_lt_top (μ := μ)).ne
      (measure_mono hsub (μ := μ))
    exact hh.trans hV4
  have hlocal := local_potential_gradient_bound q hc hn g o hr hΛ hκ hθ hK hQ hG hA
    (fun x _ => hRic x (mem_univ x)) hg u v S hu hv
    (fun t ht x _ => hmetric t ht x) heq hpos (fun t ht x _ => hbound t ht x)
    (fun t ht x _ => hcurv t ht x (gradientFun (g t) (u t) x))
    (fun t ht x _ => hvlower t ht x) (fun t ht x _ => hvgrad t ht x)
    (fun t ht x _ => hlower t ht x) (fun t ht x _ => hupper t ht x)
    (fun t ht x _ => hvol t ht x)
  dsimp only at hlocal
  apply hlocal.trans
  calc
    _ ≤ (geometricMeanValueConstant (Module.finrank ℝ E) Λ
        (κ * r ^ 2) (θ * r ^ 2) ((2 * K + 2 * Q + 1) * r ^ 2) /
        (r ^ 2 * μ.real (riemannianBallOf q o r))) *
        (Real.exp (2 * (Q + θ) * (8 * r ^ 2)) *
          (Λ * r⁻¹ ^ 2 + timeCutoffDerivConstant / (4 * r ^ 2)) *
          ((8 * r ^ 2) * Real.sqrt (Λ ^ Module.finrank ℝ E) * (2 * A) ^ 2 *
            (localGradientVolumeFactor (Module.finrank ℝ E) κ r *
              μ.real (riemannianBallOf q o r))) +
          G * A ^ 2 * ((4 * r ^ 2) * Real.sqrt (Λ ^ Module.finrank ℝ E) *
            (localGradientVolumeFactor (Module.finrank ℝ E) κ r *
              μ.real (riemannianBallOf q o r)))) := by
      gcongr
    _ = _ := by
      unfold preliminaryGradientConstant
      rw [show 2 * (Q + θ) * (8 * r ^ 2) = 16 * (Q + θ) * r ^ 2 by ring]
      have hv0 : μ.real (riemannianBallOf q o r) ≠ 0 := hvolpos.ne'
      field_simp [hr.ne', hv0]
      ring

end RicciFlow.Analysis.Parabolic
