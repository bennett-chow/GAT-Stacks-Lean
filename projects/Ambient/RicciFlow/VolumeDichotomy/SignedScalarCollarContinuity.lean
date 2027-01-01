/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedScalarCollarBasic
import RicciFlow.VolumeDichotomy.ScalarBasePolynomial

/-! # Continuity and exact scalar support of the switched density -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem continuous_scalarCollarSwitchDensity (g : SmoothRiemannianMetric I M)
    (f W : C^∞⟮I, M; ℝ⟯) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (T : ℝ) :
    Continuous (scalarCollarSwitchDensity g f W h T) := by
  let S : C^∞⟮I, M; ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
  have hQ : Continuous (calibrationOperator g f W) :=
    (((contMDiff_const.sub (metricScalar_smooth g)).mul W.contMDiff).sub
      (weightedLaplacian_contMDiff g f W)).continuous
  have hp : Continuous (fun x =>
      g.inner x (gradientFun g f x) (gradientFun g S x)) := by
    change Continuous (fun x => g.inner x (gradG g f x) (gradG g S x))
    exact (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g
      (gradG g f) (gradG g S)).continuous
  have hH : Continuous (scalarWeightH g f T) :=
    (contMDiff_laplacian_leviCivita g S.contMDiff).continuous.add (continuous_const.mul hp)
  have hd := (contDiff_infty_iff_deriv.mp hh).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  exact ((hh.continuous.comp S.contMDiff.continuous).mul hQ).add
    (W.contMDiff.continuous.mul (((hd.continuous.comp S.contMDiff.continuous).mul hH).add
      ((hdd.continuous.comp S.contMDiff.continuous).mul
        (normGradSqFun_continuous g S.contMDiff))))

omit [SigmaCompactSpace M] [T2Space M] in
/-- The whole switched density, including both profile derivatives,
vanishes strictly above the scalar band. -/
theorem scalarCollarSwitchDensity_eq_zero_above_four
    (g : SmoothRiemannianMetric I M) (f W : C^∞⟮I, M; ℝ⟯)
    (h : ℝ → ℝ) (T : ℝ) (x : M) (hx : 4 < metricScalarAt g x) :
    scalarCollarSwitchDensity g f W
      (fun s => h s * Real.smoothTransition (4 - s)) T x = 0 := by
  let H := fun s : ℝ => h s * Real.smoothTransition (4 - s)
  have he : H =ᶠ[𝓝 (metricScalarAt g x)] fun _ => 0 :=
    (eventually_gt_nhds hx).mono fun s hs => by
      simp only [H,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs.le),mul_zero]
  have h₀ := he.eq_of_nhds
  have h₁ : deriv H (metricScalarAt g x) = 0 := by rw [he.deriv_eq,deriv_const]
  have h₂ : deriv (deriv H) (metricScalarAt g x) = 0 := by
    rw [he.deriv.deriv_eq]
    rw [show deriv (fun _ : ℝ => (0:ℝ)) = fun _ => 0 from funext (fun y => deriv_const y 0),
      deriv_const]
  change H (metricScalarAt g x) * _ + W x * (deriv H (metricScalarAt g x) * _+
    deriv (deriv H) (metricScalarAt g x) * _) = 0
  rw [h₀,h₁,h₂]
  ring

end RicciFlow.VolumeDichotomy
