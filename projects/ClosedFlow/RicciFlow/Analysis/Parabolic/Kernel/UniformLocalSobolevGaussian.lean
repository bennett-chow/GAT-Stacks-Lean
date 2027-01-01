/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Kernel.ParabolicScaleGaussian
import RicciFlow.Analysis.Parabolic.Moser.MeanValueConstantPositive
import RicciFlow.Geometry.Comparison.TwoStepReferenceDoubling
import RicciFlow.Analysis.Parabolic.Davies.InverseVolumeTransfer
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

/-! # Uniform conditional Gaussian kernel bound -/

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






/-- The explicit coefficient in the uniform conditional Gaussian estimate.
It is independent of the kernel, time pair, centers and actual ball volumes. -/
def uniformGaussianConstant (n d : ℕ) (Λ θ S κ H₀ : ℝ) : ℝ :=
  (16 * standardMeanValueConstant n d Λ θ 0 S H₀ *
    standardMeanValueConstant n d Λ θ θ S H₀ * Real.sqrt (Λ ^ d) *
    doublingConstant d (κ * H₀) ^ 3) * Real.exp (θ * H₀ / 2 + (1 / 2 : ℝ))

/-- The explicit Gaussian coefficient is positive under the geometric parameter
conditions. In particular it is a legitimate constant for every allowed time pair. -/
theorem uniformGaussianConstant_pos (n d : ℕ) {Λ θ S κ H₀ : ℝ}
    (hΛ : 0 < Λ) (hd : 2 ≤ d) (hκ : 0 ≤ κ) (hH : 0 ≤ H₀) :
    0 < uniformGaussianConstant n d Λ θ S κ H₀ := by
  have hC₀ := standardMeanValueConstant_pos n d hΛ θ 0 S H₀
  have hCθ := standardMeanValueConstant_pos n d hΛ θ θ S H₀
  have hD := doublingConstant_pos d (κ * H₀) hd (mul_nonneg hκ hH)
  unfold uniformGaussianConstant
  positivity

/-- Actual Gaussian bound from one uniform local Sobolev producer and the
reference Ricci lower bound. The spatial radius is chosen internally as one
quarter of the parabolic scale. The original time faces are retained. -/
theorem kernel_gaussian_of_uniform_local_sobolev
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ} {K : KernelFunction M}
    (hkernel : IsEvolvingHeatKernel g a b K) (hg : LocallySmoothOn g (Icc a b))
    (q : SmoothRiemannianMetric I M) (n : ℕ) (hn : 2 < n) (x y : M)
    {Λ θ S H₀ : ℝ} (horizon : t - s ≤ H₀)
    (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ) (hS : 0 ≤ S)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hsob : ∀ o : M, ∀ r : ℝ, 0 < r → r ^ 2 ≤ H₀ → ∀ f : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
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
    (hRic : ricciBoundedBelowOn q univ (-κ)) :
    K x t y s ≤
      uniformGaussianConstant n (Module.finrank ℝ E) Λ θ S κ H₀ /
      Real.sqrt ((riemannianVolumeMeasure I M q).real (riemannianBallOf q x (Real.sqrt (t - s))) *
        (riemannianVolumeMeasure I M q).real (riemannianBallOf q y (Real.sqrt (t - s)))) *
      Real.exp (-(riemannianEDistOf q x y).toReal ^ 2 / (8 * Λ * (t - s))) := by
  have hτ : 0 < t - s := sub_pos.mpr hst
  let r := Real.sqrt (t - s) / 4
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr hτ) (by norm_num)
  have hradius : 4 * r = Real.sqrt (t - s) := by dsimp only [r]; ring
  have hsquare : (4 * r) ^ 2 = t - s := by rw [hradius, Real.sq_sqrt hτ.le]
  have hscale : r ^ 2 ≤ H₀ := by nlinarith [sq_nonneg r]
  have hh := kernel_gaussian_parabolic_scale hkernel hg q n hn x y horizon hΛ hθ hS
    has hst htb (fun o _ => hsob o r hr hscale) hlower hupper hvol hdim hκ
    (fun _ _ => ricciBoundedBelowOn_mono (subset_univ _) hRic) hradius
  convert hh using 1
  unfold uniformGaussianConstant
  rw [Real.exp_sub]
  rw [div_eq_mul_inv (Real.exp _) (Real.exp _), ← Real.exp_neg]
  ring_nf

end RicciFlow.Analysis.Heat.Evolving
