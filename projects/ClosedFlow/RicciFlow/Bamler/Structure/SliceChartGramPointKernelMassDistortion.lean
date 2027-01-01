/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartGramPointKernelMassChildren
import RicciFlow.Geometry.Flow.RicciFlow.MovingBall
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import DifferentialGeometry.Geometry.Metric.Family.Comparison

/-! # Volume distortion inside the curvature-radius neighbourhood

Proof of `SliceChartGramPointVolumeDistortionStatement`. On `B_t(q, s/4)` and
for times `u ∈ [t - s²/2, t]`, the radius `3s/4 < s` is admissible, so
`|Rm| ≤ (4/(3s))²` and `|Ric(v,v)| ≤ 16 |Rm| |v|²`. Integrating `∂_u g = -2 Ric`
gives `g(t) ≤ Q g(t')` with `Q ≤ e^{29}`, hence `vol_t ≤ Q² vol_{t'}` there.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- Volume distortion between `t` and `t' ∈ [t - s²/2, t]` on `B_t(q, s/4)`. -/
theorem sliceChartGramPointVolumeDistortion :
    SliceChartGramPointVolumeDistortionStatement.{u, uE} := by
  refine ⟨Real.exp (-58), Real.exp_pos _, ?_⟩
  intro E _ _ _ hE X hX hreg q t s ht hs hks hcurv U hU hUsub t' ht'
  let S := X.data.S
  let g := S.base.metric
  have hs0 : 0 < s := hs.1
  have hS : IsSolutionOn S := X.data.isSolution
  have hslabR : Icc (t - s ^ 2 / 2) t ⊆ X.domain.regular := fun r hr =>
    hreg ⟨by nlinarith only [hr.1, hks, sq_nonneg s], by linarith only [hr.2, ht.2]⟩
  have hslab : Icc (t - s ^ 2 / 2) t ⊆ X.domain.carrier :=
    hslabR.trans X.domain.regular_subset
  have hreg' : Ioo (t - s ^ 2 / 2) t ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hslabR
  set r : ℝ := 3 * s / 4 with hrdef
  have hr0 : 0 < r := by positivity
  have hrad : IsCurvatureRadius S q t r :=
    isCurvatureRadius_of_lt S hr0 (lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff hs0).mpr (by linarith only [hs0, hrdef])) hcurv)
  set K : ℝ := 2 * (16 * (r⁻¹ ^ 2)) with hKdef
  have hn : ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 = 16 := by rw [hE]; norm_num
  have hderiv (y : X.data.M) (hy : y ∈ U) (v : TangentSpace 𝓘(ℝ, E) y) :
      ∀ w ∈ Icc (t - s ^ 2 / 2) t, ∃ d : ℝ,
        HasDerivWithinAt (fun z => (g z).inner y v v) d (Icc (t - s ^ 2 / 2) t) w ∧
          |d| ≤ K * (g w).inner y v v := by
    intro w hw
    refine ⟨_, metricPDE_Icc S hS hslab hreg' w hw y v v, ?_⟩
    have htime : |w - t| ≤ r ^ 2 := by
      rw [abs_of_nonpos (by linarith only [hw.2]), hrdef]
      nlinarith only [hw.1, sq_nonneg s]
    have hyr : riemannianEDistOf (S.base.metric t) q y < ENNReal.ofReal r :=
      (hUsub hy).trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hs0, hrdef]))
    have hRm := hrad.2 w (hslab hw) htime y hyr
    have hRic := ricci_quadratic_form_le_dim_sq_rm S w y v
    rw [hn] at hRic
    have hin := metric_inner_self_nonneg (S.base.metric w) y v
    have hRic' : |ricciTensor (S.base.metric w) y v v| ≤
        16 * (r⁻¹ ^ 2) * (S.base.metric w).inner y v v :=
      hRic.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRm (by norm_num)) hin)
    rw [abs_mul, abs_neg, abs_two]
    change 2 * |ricciTensor (S.base.metric w) y v v| ≤ K * (S.base.metric w).inner y v v
    rw [hKdef]
    nlinarith only [hRic']
  set Q : ℝ := Real.exp (K * |t - t'|) with hQdef
  have hQ : 0 < Q := Real.exp_pos _
  have hcomp : ∀ y ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      (g t).inner y v v ≤ Q * (g t').inner y v v := fun y hy v =>
    inner_le_exp_mul_inner_of_abs_deriv_le g y v (hderiv y hy v)
      ⟨by nlinarith only [ht'.1, sq_nonneg s], le_rfl⟩ ht'
  have hle := volumeMeasure_restrict_le (g t') (g t) hQ hU hcomp
  have hm := Measure.le_iff'.mp hle univ
  simp only [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] at hm
  rw [hE] at hm
  have hx : K * |t - t'| ≤ 29 := by
    rw [abs_of_nonneg (by linarith only [ht'.2])]
    have hd : t - t' ≤ s ^ 2 / 2 := by linarith only [ht'.1]
    have hK0 : 0 ≤ K := by positivity
    have hrs : r⁻¹ * s = 4 / 3 := by rw [hrdef]; field_simp
    calc K * (t - t') ≤ K * (s ^ 2 / 2) := mul_le_mul_of_nonneg_left hd hK0
      _ = 16 * (r⁻¹ * s) ^ 2 := by rw [hKdef]; ring
      _ ≤ 29 := by rw [hrs]; norm_num
  have hsq : Real.sqrt (Q ^ 4) = Q ^ 2 := by
    rw [show Q ^ 4 = (Q ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hcoef : Real.exp (-58) * Real.sqrt (Q ^ 4) ≤ 1 := by
    rw [hsq, hQdef, sq, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith only [hx])
  change ENNReal.ofReal (Real.exp (-58)) * riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g t) U ≤
    riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g t') U
  calc ENNReal.ofReal (Real.exp (-58)) * riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g t) U
      ≤ ENNReal.ofReal (Real.exp (-58)) * (ENNReal.ofReal (Real.sqrt (Q ^ 4)) *
          riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g t') U) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-58) * Real.sqrt (Q ^ 4)) *
          riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g t') U := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ 1 * riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (g t') U := by
        gcongr
        exact ENNReal.ofReal_le_one.mpr hcoef
    _ = _ := one_mul _

end RicciFlow.Bamler.Structure
