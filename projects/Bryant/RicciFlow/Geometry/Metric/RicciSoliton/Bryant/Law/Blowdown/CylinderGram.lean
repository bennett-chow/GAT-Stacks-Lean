/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.CylinderDiffeomorph
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Intrinsic
import DifferentialGeometry.Geometry.Metric.Pullback.Cross

/-! # Identification of the limiting metric with the shrinking cylinder -/

noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "Cyl" => RoundLink × ℝ
local notation "Φ" => logPolarCylinderDiffeomorph

/-- The coordinate vector corresponding to cylinder translation is exactly
the Euclidean Euler field. -/
theorem logPolarCylinderDiffeomorph_axis (q : Cyl) :
    mfderiv P I₄ Φ q (cylinderAxis q) = (Φ q : Euc 4) := by
  rw [logPolarCylinderDiffeomorph_deriv,logPolarCylinderDiffeomorph_apply]
  change (Real.exp q.2 * 1) • (q.1 : Euc 4) + Real.exp q.2 •
    dIncl (n := 3) q.1 0 = _
  rw [mul_one,map_zero,smul_zero,add_zero]

theorem logPolarCylinderGram_deriv {t : ℝ} (ht : t < 1) (q : Cyl) (v w : TangentSpace P q) :
    logPolarCylinderGram t (Φ q : Euc 4) (mfderiv P I₄ Φ q v) (mfderiv P I₄ Φ q w) =
      (roundShrinkingMetric t ht).inner q v w := by
  let a := Real.exp q.2
  let θ : Euc 4 := q.1
  have ha : 0 < a := Real.exp_pos _
  have hn : ‖θ‖ = 1 := norm_eq_of_mem_sphere q.1
  have hrad : ‖a • θ‖ = a := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha,hn,mul_one]
  have hdir : radialDirection (a • θ) = θ := by
    rw [radialDirection,hrad,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  let V (u : TangentSpace P q) := (a * u.2) • θ + a • dIncl (n := 3) q.1 u.1
  have hor (u : TangentSpace P q) : ⟪θ,dIncl (n := 3) q.1 u.1⟫_ℝ = 0 := dIncl_orth _ _
  have hv (u : TangentSpace P q) : ⟪θ,V u⟫_ℝ = a * u.2 := by
    simp [V,inner_add_right,real_inner_smul_right,hn,hor]
  have hproj (u : TangentSpace P q) :
      NormalEndChart.angularPart θ (V u) = a • dIncl (n := 3) q.1 u.1 := by
    rw [NormalEndChart.angularPart,hv]
    simp [V]
  rw [logPolarCylinderDiffeomorph_deriv,logPolarCylinderDiffeomorph_deriv,
    logPolarCylinderDiffeomorph_apply]
  change logPolarCylinderGram t (a • θ) (V v) (V w) = _
  rw [logPolarCylinderGram,hdir,hrad,hproj,hproj,hv,hv,real_inner_smul_left,
    real_inner_smul_right,roundShrinkingMetric,cylinderMetric_inner]
  change _ = 4 * (1 - t) * ⟪dIncl (n := 3) q.1 v.1, dIncl (n := 3) q.1 w.1⟫_ℝ + v.2 * w.2
  field_simp

/-- The shrinking model as an honest Riemannian metric on the punctured
Euclidean chart, for computing intrinsic differential operators. -/
def puncturedShrinkingMetric (t : ℝ) (ht : t < 1) :
    SmoothRiemannianMetric I₄ puncturedBlowdown :=
  Diffeomorph.pullbackMetricCross (roundShrinkingMetric t ht) logPolarCylinderDiffeomorph.symm

theorem puncturedShrinkingMetric_pullback {t : ℝ} (ht : t < 1) :
    Diffeomorph.pullbackMetricCross (puncturedShrinkingMetric t ht) Φ =
      roundShrinkingMetric t ht :=
  Diffeomorph.pullbackMetricCross_symm_eq_iff.mpr rfl

set_option backward.isDefEq.respectTransparency false in
theorem puncturedShrinkingMetric_inner {t : ℝ} (ht : t < 1) (y : puncturedBlowdown)
    (v w : Euc 4) :
    (puncturedShrinkingMetric t ht).inner y v w = logPolarCylinderGram t y v w := by
  obtain ⟨q,rfl⟩ := logPolarCylinderDiffeomorph.surjective y
  let d := logPolarCylinderDiffeomorph.mfderivToContinuousLinearEquiv (by simp) q
  have hd := logPolarCylinderDiffeomorph.mfderivToContinuousLinearEquiv_coe
    (by simp : (∞ : ℕ∞ω) ≠ 0) (x := q)
  obtain ⟨V,rfl⟩ := d.surjective v
  obtain ⟨W,rfl⟩ := d.surjective w
  have h := Diffeomorph.pullbackMetricCross_inner (puncturedShrinkingMetric t ht) Φ q V W
  rw [puncturedShrinkingMetric_pullback] at h
  have hV : d V = mfderiv P I₄ Φ q V := congrArg (fun L : TangentSpace P q →L[ℝ] Euc 4 => L V) hd
  have hW : d W = mfderiv P I₄ Φ q W := congrArg (fun L : TangentSpace P q →L[ℝ] Euc 4 => L W) hd
  rw [hV,hW]
  exact h.symm.trans (logPolarCylinderGram_deriv ht q V W).symm

end BryantLaw
