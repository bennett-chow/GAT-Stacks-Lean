/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Integration.Measure.Pullback
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-! # The exact dimension-four density factor under pole transport -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Volume scales by a² and the density by a⁻². The result is the literal
pushforward appearing in transportedPoleMeasure, with no probability input. -/
theorem conjugate_density_measure_pullback_scale_four
    (hdim : Module.finrank ℝ E = 4) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) {a : ℝ} (ha : 0 < a)
    (ρ : M → ℝ) (hρ : Measurable ρ) :
    (riemannianVolumeMeasure 𝓘(ℝ, E) M
      (Diffeomorph.pullbackMetric (scaleMetric a ha g) Φ)).withDensity
        (fun x => ENNReal.ofReal ((a ^ 2)⁻¹*ρ (Φ x))) =
      Measure.map Φ.symm ((riemannianVolumeMeasure 𝓘(ℝ, E) M g).withDensity
        (fun x => ENNReal.ofReal (ρ x))) := by
  have hLambda : 0 ≤ (a ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg a)
  have hm : Measurable (fun x => ENNReal.ofReal ((a ^ 2)⁻¹*ρ (Φ x))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (hρ.comp Φ.continuous.measurable))
  rw [riemannianVolumeMeasure_pullback_withDensity _ Φ _ hm]
  apply congrArg (Measure.map Φ.symm)
  simp only [Φ.apply_symm_apply]
  rw [volume_scaleMetric,hdim]
  have hsqrt : ENNReal.ofReal (Real.sqrt a) ^ 4 = ENNReal.ofReal (a ^ 2) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg a)]
    congr 1
    calc
      (Real.sqrt a)^4 = ((Real.sqrt a)^2)^2 := by ring
      _ = a^2 := by rw [Real.sq_sqrt ha.le]
  rw [hsqrt,withDensity_smul_measure]
  have hd : (fun x => ENNReal.ofReal ((a ^ 2)⁻¹*ρ x)) =
      ENNReal.ofReal ((a ^ 2)⁻¹) • (fun x => ENNReal.ofReal (ρ x)) := by
    funext x
    exact ENNReal.ofReal_mul hLambda
  rw [hd,withDensity_smul (f := fun x => ENNReal.ofReal (ρ x)) _
    (ENNReal.measurable_ofReal.comp hρ),smul_smul]
  have hc : ENNReal.ofReal (a ^ 2)*ENNReal.ofReal ((a ^ 2)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg a),mul_inv_cancel₀ (pow_ne_zero 2 ha.ne'),
      ENNReal.ofReal_one]
  rw [hc,one_smul]

end RicciFlow.VolumeDichotomy
