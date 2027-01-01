/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RicciDeviation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialDecay
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.SmoothReduction

/-! # Leading Brendle pinching with a normal slot -/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Uniform smallness of the rescaled normal component follows directly from the
contracted Bianchi identity and the first scalar curvature bound. -/
theorem brendleDeviation_gradient_small (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) :
    ∀ ε > 0, ∀ᶠ x in L∞, ∀ W : TangentSpace I₄ (C.chart x), g.inner _ W W = 1 →
      |‖x‖ * brendleDeviation g f (C.chart x)
        (vec2 (I := I₄) (gradFun g f (C.chart x)) W)| ≤ ε := by
  obtain ⟨K, hK, hD⟩ := he.curvature.scalar_differential_sq C
  have hz := C.scalar_zero_of_leading he.scalar_leading
  have hR : Tendsto (fun x => (‖x‖*C.chartScalar x)*C.chartScalar x) L∞ (𝓝 0) := by
    simpa only [mul_zero, chartScalar] using he.scalar_leading.mul hz
  have hK' : Tendsto (fun x => K / ‖x‖) L∞ (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_comap
  intro ε hε
  have he₄ : 0 < ε/4 := by positivity
  filter_upwards [hD, hR.eventually (gt_mem_nhds he₄),
    hK'.eventually (gt_mem_nhds (sq_pos_of_pos he₄)), tendsto_comap.eventually_gt_atTop (0 : ℝ)]
    with x hdx hRx hKx hrad
  intro W hW
  let r := ‖x‖
  let y := C.chart x
  let R := metricScalarAt g y
  let X := gradFun g f y
  let d := mvfderiv I₄ (metricScalarAt g) y W
  let h := g.inner y X W
  have hr : 0 < r := hrad
  have hR₀ : 0 < R := hs.scalar_pos _
  have hR' : r*R^2 ≤ ε/4 := by
    change (r*R)*R < ε/4 at hRx
    linarith only [hRx]
  have hd₂ := hdx W
  change g.inner y W W = 1 at hW
  change d^2 ≤ K/r^3 * g.inner y W W at hd₂
  rw [hW, mul_one] at hd₂
  have hd' : |r*d| ≤ ε/4 := by
    apply le_of_sq_le_sq _ he₄.le
    rw [sq_abs, mul_pow]
    apply (mul_le_mul_of_nonneg_left hd₂ (sq_nonneg r)).trans
    have h₁ : r^2 * (K/r^3) = K/r := by field_simp [hr.ne']
    rw [h₁]
    exact hKx.le
  have hh : |h| ≤ 1 := by
    have hcs := Riemannian.abs_inner_le_sqrt_mul_sqrt g y X W
    rw [hW, Real.sqrt_one, mul_one] at hcs
    apply hcs.trans (Real.sqrt_le_one.mpr _)
    have hh := hs.hamilton y
    change R + g.inner y X X = 1 at hh
    linarith only [hh, hR₀]
  rw [hs.brendleDeviation_gradient]
  change |r * (-(3/2)*d - R^2*h)| ≤ ε
  have heq : r * (-(3/2)*d - R^2*h) = -(3/2)*(r*d) - (r*R^2)*h := by ring
  rw [heq]
  have hb := abs_sub (-(3/2)*(r*d)) ((r*R^2)*h)
  rw [abs_mul (-(3/2 : ℝ)) (r*d), abs_mul (r*R^2) h, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3/2),
    abs_of_nonneg (mul_nonneg hr.le (sq_nonneg R))] at hb
  have h₂ := mul_le_mul hR' hh (abs_nonneg h) he₄.le
  linarith only [hb, hd', h₂, hε]

end BryantBlueprint.NormalEndChart
