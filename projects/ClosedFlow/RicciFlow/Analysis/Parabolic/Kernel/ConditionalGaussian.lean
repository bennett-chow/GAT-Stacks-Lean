/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Kernel.TwoVariableMeanValue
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





/-- The actual kernel has a Gaussian bound with the positive-part ball
separation and actual reference-volume ratio. The scale-free local smooth-test
Sobolev estimate is the only unproved geometric analytic input; Davies, both
mean-value applications, all volume comparisons and integrations are proved. -/
theorem kernel_gaussian_with_ball_volume_ratio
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
    K x t y s ≤
      (16 * standardMeanValueConstant n (Module.finrank ℝ E) Λ θ 0 S H₀ *
        standardMeanValueConstant n (Module.finrank ℝ E) Λ θ θ S H₀ *
        Real.sqrt (Λ ^ Module.finrank ℝ E) *
        Real.sqrt ((riemannianVolumeMeasure I M q).real (riemannianBallOf q x (2 * r)) *
          (riemannianVolumeMeasure I M q).real (riemannianBallOf q y (2 * r)))) /
      ((riemannianVolumeMeasure I M q).real (riemannianBallOf q x r) *
        (riemannianVolumeMeasure I M q).real (riemannianBallOf q y r)) *
      Real.exp (θ * (t - s) / 2 -
        max ((riemannianEDistOf q x y).toReal - 4 * r) 0 ^ 2 / (4 * Λ * (t - s))) := by
  have hfc : s + 4 * r ^ 2 < t - 4 * r ^ 2 := by linarith
  have hsc : s < t - 4 * r ^ 2 := by nlinarith [sq_nonneg r]
  have hcd : t - 4 * r ^ 2 ≤ t := sub_le_self _ (by positivity)
  have hef : s ≤ s + 4 * r ^ 2 := le_add_of_nonneg_right (by positivity)
  let := hkernel.preconnectedSpace (lt_of_le_of_lt has
    (lt_of_lt_of_le (lt_of_lt_of_le hsc hcd) htb))
  have hBx : MeasurableSet (riemannianBallOf q x (2 * r)) :=
    (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist q x)
      continuous_const).measurableSet
  have hBy : MeasurableSet (riemannianBallOf q y (2 * r)) :=
    (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist q y)
      continuous_const).measurableSet
  let δ := max ((riemannianEDistOf q x y).toReal - 4 * r) 0
  have hδ : 0 ≤ δ := le_max_right _ _
  have hsep (z : M) (hz : z ∈ riemannianBallOf q x (2 * r))
      (u : M) (hu : u ∈ riemannianBallOf q y (2 * r)) :
      δ ≤ (riemannianEDistOf q z u).toReal := by
    have he : (riemannianEDistOf q x y).toReal - 2 * r - 2 * r =
        (riemannianEDistOf q x y).toReal - 4 * r := by ring
    simpa only [he, δ] using RicciFlow.Geometry.Metric.ball_pair_distance_lower_bound
      q x y (by positivity : 0 ≤ 2 * r) (by positivity : 0 ≤ 2 * r) hz hu
  let L := Real.sqrt (Λ ^ Module.finrank ℝ E) *
    Real.sqrt ((riemannianVolumeMeasure I M q).real (riemannianBallOf q y (2 * r)) *
      (riemannianVolumeMeasure I M q).real (riemannianBallOf q x (2 * r))) *
    Real.exp (θ * (t - s) / 2 - δ ^ 2 / (4 * Λ * (t - s)))
  have hpair (v : ℝ) (hv : v ∈ Icc (t - 4 * r ^ 2) t)
      (w : ℝ) (hw : w ∈ Icc s (s + 4 * r ^ 2)) :
      (∫ z in riemannianBallOf q x (2 * r), ∫ u in riemannianBallOf q y (2 * r),
        K z v u w ∂sliceVolume g w ∂sliceVolume g v) ≤ L :=
    kernel_set_pairing_uniform_reference hkernel hg q (lt_of_lt_of_le zero_lt_one hΛ)
      hθ hδ has hw.1 (lt_of_le_of_lt hw.2 (lt_of_lt_of_le hfc hv.1)) hv.2 htb
      hBy hBx hsep (fun v hv => hlower v (Ioo_subset_Icc_self hv)) hupper
      (fun v hv z => (abs_le.mp (hvol v hv z)).2)
  have hi := RicciFlow.Analysis.Integration.Measure.double_intervalIntegral_le_const hcd hef
    (F := fun v w => ∫ z in riemannianBallOf q x (2 * r),
      ∫ u in riemannianBallOf q y (2 * r), K z v u w ∂sliceVolume g w ∂sliceVolume g v)
    (continuousOn_kernel_two_set_pairing hkernel.smooth hg has hfc htb hBy hBx) hpair
  have harea : (t - (t - 4 * r ^ 2)) * (s + 4 * r ^ 2 - s) * L =
      16 * r ^ 4 * L := by ring
  rw [harea] at hi
  have hm := kernel_two_variable_mean_value hkernel hg q n hn x y hr hscale hΛ hθ hS
    has hst htb hsob hlower hupper hvol
  dsimp only at hm
  let C₁ := standardMeanValueConstant n (Module.finrank ℝ E) Λ θ 0 S H₀
  let C₂ := standardMeanValueConstant n (Module.finrank ℝ E) Λ θ θ S H₀
  let Vx := (riemannianVolumeMeasure I M q).real (riemannianBallOf q x r)
  let Vy := (riemannianVolumeMeasure I M q).real (riemannianBallOf q y r)
  have hVx : 0 < Vx := riemannian_ball_volume_pos_of_compact_enclosure q x hr le_rfl
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q x r).isCompact
  have hVy : 0 < Vy := riemannian_ball_volume_pos_of_compact_enclosure q y hr le_rfl
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q y r).isCompact
  have hcoef : 0 ≤ (C₁ / (r ^ 2 * Vx)) * (C₂ / (r ^ 2 * Vy)) :=
    mul_nonneg (div_nonneg (standardMeanValueConstant_nonneg _ _ _ _ _ _ _)
      (mul_nonneg (sq_nonneg r) hVx.le))
      (div_nonneg (standardMeanValueConstant_nonneg _ _ _ _ _ _ _)
        (mul_nonneg (sq_nonneg r) hVy.le))
  have hb := hm.trans (mul_le_mul_of_nonneg_left hi hcoef)
  convert hb using 1
  dsimp only [C₁, C₂, Vx, Vy, L, δ] at *
  rw [mul_comm ((riemannianVolumeMeasure I M q).real (riemannianBallOf q y (2 * r)))]
  field_simp [hr.ne', hVx.ne', hVy.ne']

end RicciFlow.Analysis.Heat.Evolving
