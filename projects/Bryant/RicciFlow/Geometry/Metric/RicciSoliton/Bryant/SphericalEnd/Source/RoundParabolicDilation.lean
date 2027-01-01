/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeRoundTime
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import DifferentialGeometry.Geometry.Operator.Scaling
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-! # Parabolic dilations of the round shrinking cylinder -/
noncomputable section
open Set Function MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped NNReal ENNReal Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
private abbrev PC := (𝓡 3).prod 𝓘(ℝ, ℝ)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩

/-- The same axial dilation is used at all negative times. -/
def roundAxisDilation (c : ℝ) (hc : 0 < c) : RoundCylinder ≃ₘ⟮PC,PC⟯ RoundCylinder :=
  roundTimeDilation ⟨-(c^2),neg_neg_of_pos (sq_pos_of_pos hc)⟩

theorem roundAxisDilation_apply {c : ℝ} (hc : 0 < c) (z : RoundCylinder) :
    roundAxisDilation c hc z = (z.1,c*z.2) := by
  change (z.1,Real.sqrt (- -(c^2)) * z.2) = _
  rw [neg_neg,Real.sqrt_sq hc.le]

theorem roundAxisDilation_inv_apply {c : ℝ} (hc : 0 < c) (z : RoundCylinder) :
    roundAxisDilation c⁻¹ (inv_pos.mpr hc) (roundAxisDilation c hc z) = z := by
  rw [roundAxisDilation_apply,roundAxisDilation_apply]
  simp [inv_mul_cancel_left₀ hc.ne']

private theorem dilated_inner {c : ℝ} (hc : 0 < c) (t : Iio (0 : ℝ))
    (x : RoundCylinder) (v w : TangentSpace PC x) :
    let ψ := roundAxisDilation c hc
    let u : Iio (0 : ℝ) := ⟨c^2*t,mul_neg_of_pos_of_neg (sq_pos_of_pos hc) t.2⟩
    (cylinderSliceMetric u).inner (ψ x) (mfderiv PC PC ψ x v) (mfderiv PC PC ψ x w) =
      c^2 * (cylinderSliceMetric t).inner x v w := by
  dsimp only
  rw [cylinderSliceMetric_inner,cylinderSliceMetric_inner]
  unfold roundAxisDilation
  rw [roundTimeDilation_mfderiv _ x v,roundTimeDilation_mfderiv _ x w]
  simp only [neg_neg,Real.sqrt_sq hc.le]
  let B := (roundMetric (E := Euc 4) (n := 3)).inner x.1 v.1 w.1
  change (-4 * (c^2*(t : ℝ))) * B + (c * v.2) * (c * w.2) =
    c^2 * ((-4 * (t : ℝ)) * B + v.2*w.2)
  ring

theorem roundAxisDilation_metric {c : ℝ} (hc : 0 < c) (t : Iio (0 : ℝ)) :
    let u : Iio (0 : ℝ) := ⟨c^2*t,mul_neg_of_pos_of_neg (sq_pos_of_pos hc) t.2⟩
    Diffeomorph.pullbackMetricCross (cylinderSliceMetric u) (roundAxisDilation c hc) =
      scaleMetric (c^2) (sq_pos_of_pos hc) (cylinderSliceMetric t) := by
  intro u
  ext z v w
  rw [Diffeomorph.pullbackMetricCross_inner,scaleMetric_inner]
  exact dilated_inner hc t z v w

theorem roundAxisDilation_edist {c : ℝ} (hc : 0 < c) (t : Iio (0 : ℝ)) (x y : RoundCylinder) :
    let u : Iio (0 : ℝ) := ⟨c^2*t,mul_neg_of_pos_of_neg (sq_pos_of_pos hc) t.2⟩
    cylinderSliceEDist u (roundAxisDilation c hc x) (roundAxisDilation c hc y) =
      ENNReal.ofReal c * cylinderSliceEDist t x y := by
  intro u
  unfold cylinderSliceEDist
  rw [← riemannianEDistOf_pullbackMetricCross,roundAxisDilation_metric,edistOf_scale,
    Real.sqrt_sq hc.le]

theorem roundAxisDilation_conjugate {c : ℝ} (hc : 0 < c) (t : Iio (0 : ℝ)) :
    Measure.map (roundAxisDilation c hc) (cylinderConjugate t) = cylinderConjugate (c^2*t) := by
  have he : ⇑(roundAxisDilation c hc) = Prod.map (id : RoundLink → RoundLink) (c * ·) :=
    funext (roundAxisDilation_apply hc)
  rw [he]
  unfold cylinderConjugate
  rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop),Measure.map_id,
    ProbabilityTheory.gaussianReal_map_const_mul,mul_zero]
  congr 2
  ext
  have ht : (t : ℝ) < 0 := t.2
  have hu := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) ht.le
  simp only [NNReal.coe_mul,NNReal.coe_mk,Real.coe_toNNReal',
    max_eq_left (show (0 : ℝ) ≤ -2*(t : ℝ) by linarith),
    max_eq_left (show (0 : ℝ) ≤ -2*(c^2*(t : ℝ)) by linarith)]
  ring

theorem roundAxisDilation_heatOperator {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : t < 0)
    (φ : RoundCylinder → ℝ) (hφ : ContMDiff PC 𝓘(ℝ) ∞ φ) (x : RoundCylinder) :
    cylinderHeatOperator t (φ ∘ roundAxisDilation c hc) x =
      c^2 * cylinderHeatOperator (c^2*t) φ (roundAxisDilation c hc x) := by
  let u : Iio (0 : ℝ) := ⟨c^2*t,mul_neg_of_pos_of_neg (sq_pos_of_pos hc) ht⟩
  simp only [cylinderHeatOperator,dite_eq_left ht,dite_eq_left (show c^2*t < 0 from u.2)]
  let ψ := roundAxisDilation c hc
  let g := cylinderSliceMetric ⟨t,ht⟩
  have hφ₂ : ContMDiffAt PC 𝓘(ℝ) 2 φ (ψ x) := hφ.contMDiffAt.of_le (by simp)
  have hw := laplacian_pullbackCross (cylinderSliceMetric u) ψ hφ₂
  have hmet : Diffeomorph.pullbackMetricCross (cylinderSliceMetric u) ψ =
      scaleMetric (c^2) (sq_pos_of_pos hc) g := roundAxisDilation_metric hc ⟨t,ht⟩
  rw [hmet, show LeviCivita (scaleMetric (c^2) (sq_pos_of_pos hc) g) = LeviCivita g from
    lcConn_scaleMetric _ _ _, laplacian_scaleMetric _ _ _ _
    ((gradientFun_contMDiffAt g (hφ.comp ψ.contMDiff).contMDiffAt).mdifferentiableAt (by simp))]
    at hw
  change laplacian (LeviCivita g) g (φ ∘ ψ) x = _
  rw [← hw,mul_inv_cancel_left₀ (sq_pos_of_pos hc).ne']

end BryantBlueprint.SphericalEnd
