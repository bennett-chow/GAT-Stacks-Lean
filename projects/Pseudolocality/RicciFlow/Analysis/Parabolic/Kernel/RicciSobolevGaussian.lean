/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Kernel.DoublingGaussian
import RicciFlow.Geometry.Comparison.NormedReferenceDoubling
import RicciFlow.Analysis.Parabolic.Davies.DoublingVolumeRatio
import RicciFlow.Analysis.Parabolic.Davies.BallSeparationExponent
import RicciFlow.Analysis.Parabolic.Davies.UniformReferencePairing
import RicciFlow.Analysis.Integration.Measure.RectangleIntegralBound
import RicciFlow.Geometry.Metric.Distance.BallPairSeparation
import RicciFlow.Analysis.Parabolic.Kernel.BackwardMeanValue
import RicciFlow.Analysis.Parabolic.Kernel.TwoWindowAveraging
import RicciFlow.Analysis.Parabolic.Moser.MeanValueConstant
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Heat.Evolving.KernelConnected
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Two-variable mean value for the actual evolving kernel -/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis.Parabolic.Energy
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Analysis.Parabolic.Moser
open RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩








/-- Actual local Ricci lower bounds supply the two doubling inequalities in
the conditional Gaussian estimate. The only remaining analytic prerequisite
is the displayed scale-free smooth-test Sobolev estimate. -/
theorem kernel_gaussian_of_local_ricci_and_sobolev
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ} {K : KernelFunction M}
    (hkernel : IsEvolvingHeatKernel g a b K) (hg : LocallySmoothOn g (Icc a b))
    (q : SmoothRiemannianMetric I M) (n : ℕ) (hn : 2 < n) (x y : M)
    {r Λ θ S H₀ : ℝ} (hr : 0 < r) (hscale : (2 * r) ^ 2 ≤ H₀)
    (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ) (hS : 0 ≤ S)
    (has : a ≤ s) (hst : s + 8 * r ^ 2 < t) (htb : t ≤ b)
    (hsob : ∀ o ∈ ({x, y} : Set M), ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ riemannianBallOf q o (2 * r) →
      (∫ x, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂riemannianVolumeMeasure I M q) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
      (S * r ^ 2 /
        ((riemannianVolumeMeasure I M q).real (riemannianBallOf q o r)) ^ (2 / (n : ℝ))) *
        ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x) ∂riemannianVolumeMeasure I M q) +
          (r ^ 2)⁻¹ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (hlower : ∀ v ∈ Icc s t, ∀ z, ∀ w : TangentSpace I z,
      q.inner z w w ≤ Λ * (g v).inner z w w)
    (hupper : ∀ v ∈ Icc s t, ∀ z, ∀ w : TangentSpace I z,
      (g v).inner z w w ≤ Λ * q.inner z w w)
    (hvol : ∀ v ∈ Ioo s t, ∀ z, |(1 / 2) * traceTimeDerivMetric I g v z| ≤ θ) 
    (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ o ∈ ({x, y} : Set M),
      ricciBoundedBelowOn q (riemannianBallOf q o (2 * r)) (-κ)) :
    K x t y s ≤
      (16 * standardMeanValueConstant n (Module.finrank ℝ E) Λ θ 0 S H₀ *
        standardMeanValueConstant n (Module.finrank ℝ E) Λ θ θ S H₀ *
        Real.sqrt (Λ ^ Module.finrank ℝ E) * doublingConstant (Module.finrank ℝ E) (κ * H₀)) /
      Real.sqrt ((riemannianVolumeMeasure I M q).real (riemannianBallOf q x r) *
        (riemannianVolumeMeasure I M q).real (riemannianBallOf q y r)) *
      Real.exp (θ * (t - s) / 2 + (1 / 2 : ℝ) -
        (riemannianEDistOf q x y).toReal ^ 2 / (8 * Λ * (t - s))) := by
  have hH : 0 ≤ H₀ := le_trans (sq_nonneg _) hscale
  have hrscale : r ^ 2 ≤ H₀ := by nlinarith [sq_nonneg r]
  have hst' : s < t := by nlinarith [sq_nonneg r]
  let := hkernel.preconnectedSpace (lt_of_le_of_lt has (lt_of_lt_of_le hst' htb))
  apply kernel_gaussian_of_ball_doubling hkernel hg q n hn x y hr hrscale hΛ hθ hS
    has hst htb hsob hlower hupper hvol
    (doublingConstant_pos _ _ hdim (mul_nonneg hκ hH)).le
  intro o ho
  have hd := RicciFlow.Geometry.Comparison.reference_ball_uniform_doubling_real_normed
    q o hdim hκ hH (by positivity : 0 < 2 * r) hscale (hRic o ho)
  have half : (2 * r) / 2 = r := by ring
  simpa only [half] using hd

end RicciFlow.Analysis.Heat.Evolving
