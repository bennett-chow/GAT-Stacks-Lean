/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalHarnack.Kernel
import RicciFlow.Analysis.Parabolic.Moser.BallVolumeNormalization

/-! # Actual local diagonal control from Harnack and conserved heat mass -/
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrating local Harnack over an actual ball and using conserved kernel
mass gives a diagonal bound. The positive finite ball volume is derived. -/
theorem local_heatKernel_diagonal_volume_bound
    (g : SmoothRiemannianMetric I M) (hn : 2 ≤ Module.finrank ℝ E)
    {t κ r ρ : ℝ} (ht : 0 < t) (hκ : 0 ≤ κ) (hr : 0 < r)
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (hscale : (2 * t) * (κ + (r⁻¹) ^ 2) ≤ 1) :
    heatKernel g t o o ≤
      (2 : ℝ) ^ localLiYauConstant (Module.finrank ℝ E) *
        Real.exp (ρ ^ 2 / (2 * t)) /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o ρ) := by
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g o ρ
  let C := (2 : ℝ) ^ localLiYauConstant (Module.finrank ℝ E) *
    Real.exp (ρ ^ 2 / (2 * t))
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hU : MeasurableSet U :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hV : 0 < μ.real U := riemannian_ball_volume_pos_of_compact_enclosure
    g o hρ le_rfl ((RiemannianMetricComplete.of_compact g).closedEBall_isCompact o ρ)
  have hi : Integrable (fun y => heatKernel g (2 * t) y o) μ :=
    (heatKernel_left_contMDiff g (by positivity : 0 < 2 * t) o).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (y : M) (hy : y ∈ U) : heatKernel g t o o ≤ C * heatKernel g (2 * t) y o := by
    have hy' : y ∈ riemannianBallOf g o r := hy.trans_le (ENNReal.ofReal_le_ofReal hρr)
    have hh := local_heatKernel_harnack_from_center g hn ht (by linarith : t < 2 * t)
      hκ hr o o hRic hscale y hy'
    have hd : (riemannianEDistOf g o y).toReal < ρ := ENNReal.toReal_lt_of_lt_ofReal hy
    have hexp : Real.exp ((riemannianEDistOf g o y).toReal ^ 2 / (2 * t)) ≤
        Real.exp (ρ ^ 2 / (2 * t)) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [ENNReal.toReal_nonneg (a := riemannianEDistOf g o y)]
    have heq : (2 * t) / t = 2 := by field_simp
    rw [heq, show 2 * t - t = t by ring] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (by positivity))
      (heatKernel_nonneg g (by positivity) y o))
  have hb := setIntegral_mono_on (integrable_const _).integrableOn
    (hi.const_mul C).integrableOn hU hpoint
  have hm := setIntegral_le_integral (s := U) hi
    (Eventually.of_forall fun y => heatKernel_nonneg g (by positivity) y o)
  have hmass : ∫ y, heatKernel g (2 * t) y o ∂μ = 1 := by
    simp_rw [heatKernel_symm g (2 * t) _ o]
    exact integral_heatKernel g (by positivity) o
  rw [hmass] at hm
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul,
    integral_const_mul] at hb
  apply (le_div_iff₀ hV).mpr
  have hh := hb.trans (mul_le_mul_of_nonneg_left hm hC)
  simpa only [mul_one, mul_comm (μ.real U)] using hh

end RicciFlow.Analysis.Parabolic
