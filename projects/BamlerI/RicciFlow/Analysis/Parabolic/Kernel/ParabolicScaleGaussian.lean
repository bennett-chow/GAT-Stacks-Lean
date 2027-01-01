/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Kernel.RicciSobolevGaussian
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

/-! # Conditional Gaussian bound at the parabolic spatial scale -/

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






/-- The actual conditional Gaussian estimate at the parabolic spatial scale.
The coefficient depends only on the displayed dimension, comparison, Ricci,
volume-rate, Sobolev and horizon parameters. Actual ball volumes are taken at
radius `sqrt(t-s)`; no noncollapsing assumption is needed. -/
theorem kernel_gaussian_parabolic_scale
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ} {K : KernelFunction M}
    (hkernel : IsEvolvingHeatKernel g a b K) (hg : LocallySmoothOn g (Icc a b))
    (q : SmoothRiemannianMetric I M) (n : ℕ) (hn : 2 < n) (x y : M)
    {r Λ θ S H₀ : ℝ} (horizon : t - s ≤ H₀)
    (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ) (hS : 0 ≤ S)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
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
      ricciBoundedBelowOn q (riemannianBallOf q o (4 * r)) (-κ))
    (hradius : 4 * r = Real.sqrt (t - s)) :
    K x t y s ≤
      (16 * standardMeanValueConstant n (Module.finrank ℝ E) Λ θ 0 S H₀ *
        standardMeanValueConstant n (Module.finrank ℝ E) Λ θ θ S H₀ *
        Real.sqrt (Λ ^ Module.finrank ℝ E) * doublingConstant (Module.finrank ℝ E) (κ * H₀) ^ 3) /
      Real.sqrt ((riemannianVolumeMeasure I M q).real (riemannianBallOf q x (Real.sqrt (t - s))) *
        (riemannianVolumeMeasure I M q).real (riemannianBallOf q y (Real.sqrt (t - s)))) *
      Real.exp (θ * H₀ / 2 + (1 / 2 : ℝ) -
        (riemannianEDistOf q x y).toReal ^ 2 / (8 * Λ * (t - s))) := by
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hr : 0 < r := by
    have h := Real.sqrt_pos.mpr hτ
    rw [← hradius] at h
    linarith
  have hH : 0 ≤ H₀ := le_trans hτ.le horizon
  have hsquare : (4 * r) ^ 2 = t - s := by rw [hradius, Real.sq_sqrt hτ.le]
  have hscale : (4 * r) ^ 2 ≤ H₀ := hsquare.trans_le horizon
  have hsmall : (2 * r) ^ 2 ≤ H₀ := by nlinarith [sq_nonneg r]
  have hgap : s + 8 * r ^ 2 < t := by nlinarith [sq_pos_of_pos hr]
  let := hkernel.preconnectedSpace (lt_of_le_of_lt has (lt_of_lt_of_le hst htb))
  have hm := kernel_gaussian_of_local_ricci_and_sobolev hkernel hg q n hn x y hr hsmall
    hΛ hθ hS has hgap htb hsob hlower hupper hvol hdim hκ
    (fun o ho => ricciBoundedBelowOn_mono
      (riemannianBallOf_mono q o (by linarith : 2 * r ≤ 4 * r)) (hRic o ho))
  let D := doublingConstant (Module.finrank ℝ E) (κ * H₀)
  have hD : 0 < D := doublingConstant_pos _ _ hdim (mul_nonneg hκ hH)
  let V := fun o ρ => (riemannianVolumeMeasure I M q).real (riemannianBallOf q o ρ)
  have hV (o : M) {ρ : ℝ} (hρ : 0 < ρ) : 0 < V o ρ :=
    riemannian_ball_volume_pos_of_compact_enclosure q o hρ le_rfl
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o ρ).isCompact
  have hX := RicciFlow.Geometry.Comparison.reference_ball_two_step_doubling_real
    q x hdim hκ hH hr hscale (hRic x (by simp))
  have hY := RicciFlow.Geometry.Comparison.reference_ball_two_step_doubling_real
    q y hdim hκ hH hr hscale (hRic y (by simp))
  have hratio := inverse_sqrt_volume_transfer (hV x hr) (hV y hr)
    (hV x (by positivity : 0 < 4 * r)) (hV y (by positivity : 0 < 4 * r)) hX hY
  let A₀ := 16 * standardMeanValueConstant n (Module.finrank ℝ E) Λ θ 0 S H₀ *
    standardMeanValueConstant n (Module.finrank ℝ E) Λ θ θ S H₀ *
    Real.sqrt (Λ ^ Module.finrank ℝ E)
  have hA₀ : 0 ≤ A₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (standardMeanValueConstant_nonneg _ _ _ _ _ _ _))
      (standardMeanValueConstant_nonneg _ _ _ _ _ _ _)) (Real.sqrt_nonneg _)
  have hcoef : A₀ * D / Real.sqrt (V x r * V y r) ≤
      A₀ * D ^ 3 / Real.sqrt (V x (4 * r) * V y (4 * r)) := by
    have hh := mul_le_mul_of_nonneg_left hratio (mul_nonneg hA₀ hD.le)
    convert hh using 1 <;> ring
  have he : Real.exp (θ * (t - s) / 2 + (1 / 2 : ℝ) -
      (riemannianEDistOf q x y).toReal ^ 2 / (8 * Λ * (t - s))) ≤
      Real.exp (θ * H₀ / 2 + (1 / 2 : ℝ) -
        (riemannianEDistOf q x y).toReal ^ 2 / (8 * Λ * (t - s))) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left horizon hθ]
  have hb := hm.trans (mul_le_mul hcoef he (Real.exp_pos _).le
    (div_nonneg (mul_nonneg hA₀ (pow_nonneg hD.le 3)) (Real.sqrt_nonneg _)))
  simpa only [A₀, D, V, hradius] using hb

end RicciFlow.Analysis.Heat.Evolving
