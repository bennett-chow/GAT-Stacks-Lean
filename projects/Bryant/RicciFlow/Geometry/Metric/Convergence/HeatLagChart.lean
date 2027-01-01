/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
import DifferentialGeometry.Geometry.Metric.Scaling
import Mathlib.Geometry.Manifold.Diffeomorph

/-! # Affine charts at the heat-lag length scale -/
noncomputable section
open Set Function Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped ContDiff Manifold Topology
namespace RicciFlow.Geometry.Metric
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An affine coordinate change with differential equal to a dilated prescribed frame. -/
def heatChartAffine (p : V) (L : V ≃L[ℝ] V) (a : ℝ) (ha : 0 < a) : V ≃ₘ[ℝ] V where
  toFun v := p + a • L v
  invFun y := L.symm (a⁻¹ • (y-p))
  left_inv v := by simp [smul_smul,ha.ne']
  right_inv y := by simp [smul_smul,ha.ne']
  contMDiff_toFun := (contDiff_const.add (contDiff_const.smul L.contDiff)).contMDiff
  contMDiff_invFun := (L.symm.contDiff.comp
    (contDiff_const.smul (contDiff_id.sub contDiff_const))).contMDiff

theorem mfderiv_heatChartAffine (p : V) (L : V ≃L[ℝ] V) (a : ℝ) (ha : 0 < a) (x v : V) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (heatChartAffine p L a ha) x v = a • L v := by
  have h := (L : V →L[ℝ] V).hasFDerivAt (x := x)
  have h' := (h.const_smul a).const_add p
  rw [mfderiv_eq_fderiv]
  exact congrArg (fun D : V →L[ℝ] V => D v) h'.fderiv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The derivative's heat length cancels the inverse heat-lag metric scaling. -/
theorem heatChartAffine_scaled_quadratic (g : SmoothRiemannianMetric I M) (f : V → M)
    (p : V) (L : V ≃L[ℝ] V) (τ : ℝ) (hτ : 0 < τ) (x v : V)
    (hf : MDifferentiableAt 𝓘(ℝ, V) I f (heatChartAffine p L (Real.sqrt τ)
      (Real.sqrt_pos.mpr hτ) x)) :
    let A := heatChartAffine p L (Real.sqrt τ) (Real.sqrt_pos.mpr hτ)
    let w := mfderiv 𝓘(ℝ, V) I (f ∘ A) x v
    (scaleMetric τ⁻¹ (inv_pos.mpr hτ) g).inner (f (A x)) w w =
      pullbackMetricCoefficients g f (A x) (L v) (L v) := by
  intro A w
  have hw : w = Real.sqrt τ • mfderiv 𝓘(ℝ, V) I f (A x) (L v) := by
    have hd : MDifferentiableAt 𝓘(ℝ, V) I f (A x) := hf
    have h := mfderiv_comp_apply x hd (A.contMDiff.mdifferentiableAt (by simp)) v
    exact h.trans ((congrArg (mfderiv 𝓘(ℝ, V) I f (A x))
      (mfderiv_heatChartAffine p L _ _ x v)).trans (map_smul _ _ _))
  rw [hw, scaleMetric_inner, pullbackMetricCoefficients_apply]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hτ.le]
end RicciFlow.Geometry.Metric
