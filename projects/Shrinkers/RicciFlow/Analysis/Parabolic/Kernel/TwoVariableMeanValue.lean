/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Kernel.ForwardMeanValue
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




/-- The checked forward and backward mean-value producers give an actual
two-variable kernel average on separated cylinders. The only analytic input
remaining is the displayed geometric smooth-test Sobolev estimate at the two
centers; every regularity and integrability premise is produced internally. -/
theorem kernel_two_variable_mean_value
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ} {K : KernelFunction M}
    (hkernel : IsEvolvingHeatKernel g a b K) (hg : LocallySmoothOn g (Icc a b))
    (q : SmoothRiemannianMetric I M) (n : ℕ) (hn : 2 < n) (x y : M)
    {r Λ θ S H₀ : ℝ} (hr : 0 < r) (hscale : r ^ 2 ≤ H₀)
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
    (hvol : ∀ v ∈ Ioo s t, ∀ z, |(1 / 2) * traceTimeDerivMetric I g v z| ≤ θ) :
    let C₁ := standardMeanValueConstant n (Module.finrank ℝ E) Λ θ 0 S H₀ /
      (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q x r))
    let C₂ := standardMeanValueConstant n (Module.finrank ℝ E) Λ θ θ S H₀ /
      (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q y r))
    K x t y s ≤ (C₁ * C₂) *
      ∫ v in (t - 4 * r ^ 2)..t, ∫ w in s..(s + 4 * r ^ 2),
        ∫ z in riemannianBallOf q x (2 * r), ∫ u in riemannianBallOf q y (2 * r),
          K z v u w ∂sliceVolume g w ∂sliceVolume g v := by
  dsimp only
  have hfc : s + 4 * r ^ 2 < t - 4 * r ^ 2 := by linarith
  have hsc : s < t - 4 * r ^ 2 := by nlinarith [sq_nonneg r]
  have hcd : t - 4 * r ^ 2 ≤ t := sub_le_self _ (by positivity)
  have hef : s ≤ s + 4 * r ^ 2 := le_add_of_nonneg_right (by positivity)
  have hBx : MeasurableSet (riemannianBallOf q x (2 * r)) :=
    (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist q x)
      continuous_const).measurableSet
  have hBy : MeasurableSet (riemannianBallOf q y (2 * r)) :=
    (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist q y)
      continuous_const).measurableSet
  refine kernel_two_window_average_of_mean_value hkernel.smooth hg has le_rfl hcd hef hfc htb
    hBy hBx x y (div_nonneg (standardMeanValueConstant_nonneg _ _ _ _ _ _ _)
      (mul_nonneg (sq_nonneg r) measureReal_nonneg)) ?_ ?_
  · exact kernel_forward_mean_value hkernel hg q n hn x y hr hscale hΛ hθ hS has hsc htb
      (hsob x (by simp))
      (fun v hv z _ => hlower v ⟨le_trans hsc.le hv.1, hv.2⟩ z)
      (fun v hv z _ => hupper v ⟨le_trans hsc.le hv.1, hv.2⟩ z)
      (fun v hv z _ => (abs_le.mp (hvol v ⟨lt_trans hsc hv.1, hv.2⟩ z)).2)
  · intro v hv z _
    exact kernel_backward_mean_value hkernel hg q n hn z y hr hscale hΛ hθ hS has
      (lt_of_lt_of_le hfc hv.1) (le_trans hv.2 htb) (hsob y (by simp))
      (fun w hw u _ => hlower w ⟨hw.1, le_trans hw.2 (le_trans hfc.le hcd)⟩ u)
      (fun w hw u _ => hupper w ⟨hw.1, le_trans hw.2 (le_trans hfc.le hcd)⟩ u)
      (fun w hw u _ => hvol w ⟨hw.1, lt_of_lt_of_le (lt_trans hw.2 hfc) hcd⟩ u)

end RicciFlow.Analysis.Heat.Evolving
