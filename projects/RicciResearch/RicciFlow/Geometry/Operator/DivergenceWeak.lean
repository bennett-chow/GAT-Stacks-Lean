/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! Smooth weak divergence identities on a closed manifold imply the
pointwise divergence equation for the actual metric and volume. -/

noncomputable section
open Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smooth vector field representing a smooth density variation against
every smooth test has that variation as its negative divergence everywhere. -/
theorem neg_divergence_eq_of_integral_tangentSectionAction_eq
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (q : C^∞⟮I, M; ℝ⟯)
    (hweak : ∀ h : C^∞⟮I, M; ℝ⟯,
      (∫ y, tangentSectionAction X h y ∂riemannianVolumeMeasure I M g) =
        ∫ y, h y * q y ∂riemannianVolumeMeasure I M g) (x : M) :
    -divergenceG g X x = q x := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let f : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y => -divergenceG g X y - q y, (divergence_g_contMDiff g X).neg.sub q.contMDiff⟩
  have hd := (divergence_g_contMDiff g X).continuous
  have hi : Integrable (fun y => f y * divergenceG g X y) μ :=
    (f.contMDiff.continuous.mul hd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun y => f y * q y) μ :=
    (f.contMDiff.continuous.mul q.contMDiff.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hibp := integral_tangentSectionAction_eq_neg_integral_smul_divergence g
    f.contMDiff X (HasCompactSupport.of_compactSpace _)
  have hz : (∫ y, (f y) ^ 2 ∂μ) = 0 := by
    calc
      _ = ∫ y, -(f y * divergenceG g X y) - f y * q y ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with y
        change (-divergenceG g X y - q y) ^ 2 =
          -((-divergenceG g X y - q y) * divergenceG g X y) -
            (-divergenceG g X y - q y) * q y
        ring
      _ = -(∫ y, f y * divergenceG g X y ∂μ) - ∫ y, f y * q y ∂μ := by
        have hneg : Integrable (fun y => -(f y * divergenceG g X y)) μ := hi.neg
        rw [integral_sub hneg hj, integral_neg]
      _ = 0 := by rw [← hibp, hweak f, sub_self]
  have hc : Continuous (fun y => (f y) ^ 2) := f.contMDiff.continuous.pow 2
  have hsq := hc.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg (f y)) hsq).mp hz
  have he := congrFun (Measure.eq_of_ae_eq hae hc continuous_zero) x
  have hf := sq_eq_zero_iff.mp he
  exact sub_eq_zero.mp hf

end RicciFlow.Geometry.Operator
