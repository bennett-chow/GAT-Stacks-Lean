/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.RegularizedSqrtGradient
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientLipschitz

/-! A local Kato bound gives actual intrinsic Lipschitz control through zero energy. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A smooth nonnegative energy satisfying the actual Kato bound on a buffered
ball has an intrinsically Lipschitz square root on the closed inner ball.
Zeros of the energy are allowed. -/
theorem edist_sqrt_energy_le_of_ball_kato_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 3 * r < ρ)
    {e : M → ℝ} (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ x, 0 ≤ e x)
    {K : ℝ≥0} (hK : ∀ x ∈ riemannianBallOf g o ρ,
      normGradSqFun g e x ≤ 4 * (K : ℝ) ^ 2 * e x)
    {x y : M} (hx : x ∈ riemannianClosedBallOf g o r)
    (hy : y ∈ riemannianClosedBallOf g o r) :
    edist (Real.sqrt (e x)) (Real.sqrt (e y)) ≤
      (K : ℝ≥0∞) * riemannianEDistOf g x y := by
  let ε (i : ℕ) : ℝ := ((i : ℝ) + 1)⁻¹
  have hε (i : ℕ) : 0 < ε i := by dsimp only [ε]; positivity
  have hεzero : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let F (i : ℕ) (z : M) := Real.sqrt (ε i + e z)
  have hF (i : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (F i) :=
    contMDiff_sqrt_pos_add e he he0 (hε i)
  have hgrad (i : ℕ) (z : M) (hz : z ∈ riemannianBallOf g o ρ) :
      Real.sqrt (g.inner z (gradFun g (F i) z) (gradFun g (F i) z)) ≤ K := by
    have hh := normGradSqFun_sqrt_pos_add_le_of_energy_bound g he he0
      (sq_nonneg (K : ℝ)) (hε i) (hK z hz)
    exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq K.coe_nonneg)
  have ht (z : M) : Tendsto (fun i => F i z) atTop (𝓝 (Real.sqrt (e z))) := by
    have hz : Tendsto (fun i => ε i + e z) atTop (𝓝 (e z)) := by
      simpa only [zero_add] using hεzero.add_const (e z)
    exact (Real.continuous_sqrt.tendsto (e z)).comp hz
  apply le_of_tendsto ((ht x).edist (ht y))
  apply Eventually.of_forall
  intro i
  have hh := enorm_sub_le_edist_mul_of_ball_gradient_bound g hg o hr hρ
    ((hF i).of_le (by simp)).contMDiffOn (hgrad i) hx hy
  rw [← edist_eq_enorm_sub, edist_comm (F i y) (F i x), mul_comm] at hh
  exact hh
end DifferentialGeometry
