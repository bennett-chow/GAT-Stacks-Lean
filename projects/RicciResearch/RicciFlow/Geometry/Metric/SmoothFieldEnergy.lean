/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.PositiveWeightedLaplacian
import RicciFlow.LinearAlgebra.PositiveFormDual

/-!
# The energy pairing of smooth tangent fields

All integrals use the given Riemannian metric and measure. The sharp dual
coefficient is attained within smooth fields, including the zero-energy case.
Via the musical isometry this is the variational input for one-form data.
The construction of the particular field from the bundle heat kernel is a
separate analytic dependency.
-/

noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

private theorem integrable_field_pairing (g : SmoothRiemannianMetric I M)
    (μ : Measure M) [IsFiniteMeasure μ]
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Integrable (fun y => g.inner y (X y) (Y y)) μ :=
  (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g X Y).continuous
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The actual integral energy pairing, bundled as a bilinear form. -/
def smoothFieldEnergy (g : SmoothRiemannianMetric I M) (μ : Measure M)
    [IsFiniteMeasure μ] :
    LinearMap.BilinForm ℝ Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun X :=
    { toFun Y := ∫ y, g.inner y (X y) (Y y) ∂μ
      map_add' Y Z := by
        change (∫ y, g.inner y (X y) (Y y + Z y) ∂μ) = _
        simp_rw [map_add]
        exact integral_add (integrable_field_pairing g μ X Y)
          (integrable_field_pairing g μ X Z)
      map_smul' c Y := by
        change (∫ y, g.inner y (X y) (c • Y y) ∂μ) = _
        simp_rw [map_smul, smul_eq_mul]
        exact integral_const_mul c _ }
  map_add' X Z := by
    ext Y
    change (∫ y, g.inner y (X y + Z y) (Y y) ∂μ) = _
    simp_rw [map_add, add_apply]
    exact integral_add (integrable_field_pairing g μ X Y)
      (integrable_field_pairing g μ Z Y)
  map_smul' c X := by
    ext Y
    change (∫ y, g.inner y (c • X y) (Y y) ∂μ) = _
    simp_rw [map_smul, smul_apply, smul_eq_mul]
    exact integral_const_mul c _

/-- Evaluation uses the geometric fiber inner product. -/
theorem smoothFieldEnergy_apply (g : SmoothRiemannianMetric I M)
    (μ : Measure M) [IsFiniteMeasure μ]
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    smoothFieldEnergy g μ X Y = ∫ y, g.inner y (X y) (Y y) ∂μ := rfl

/-- The integral pairing is positive semidefinite for every finite Borel measure. -/
theorem smoothFieldEnergy_isPosSemidef (g : SmoothRiemannianMetric I M)
    (μ : Measure M) [IsFiniteMeasure μ] : (smoothFieldEnergy g μ).IsPosSemidef where
  isSymm := ⟨fun X Y => integral_congr_ae
    (Filter.Eventually.of_forall (fun y => g.symm y (X y) (Y y)))⟩
  nonneg X := integral_nonneg (fun y => by
    by_cases h : X y = 0
    · simp [h]
    · exact (g.pos y _ h).le)

/-- The directional energy estimate for arbitrary smooth fields. -/
theorem smoothFieldEnergy_sq_le (g : SmoothRiemannianMetric I M)
    (μ : Measure M) [IsFiniteMeasure μ]
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (∫ y, g.inner y (X y) (Y y) ∂μ) ^ 2 ≤
      (∫ y, g.inner y (X y) (X y) ∂μ) *
        (∫ y, g.inner y (Y y) (Y y) ∂μ) :=
  (smoothFieldEnergy_isPosSemidef g μ).sq_apply_le X Y

/-- The optimal coefficient over smooth unit-energy data is the actual energy
of the representing field. The supremum is attained, not just approximated. -/
theorem smoothFieldEnergy_isGreatest (g : SmoothRiemannianMetric I M)
    (μ : Measure M) [IsFiniteMeasure μ]
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsGreatest {r : ℝ | ∃ Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      (∫ y, g.inner y (Y y) (Y y) ∂μ) ≤ 1 ∧
        r = (∫ y, g.inner y (X y) (Y y) ∂μ) ^ 2}
      (∫ y, g.inner y (X y) (X y) ∂μ) :=
  (smoothFieldEnergy_isPosSemidef g μ).isGreatest_sq_pairing_unit_energy X

/-- Supremum version of the sharp coefficient with smooth competitors. -/
theorem smoothFieldEnergy_sSup (g : SmoothRiemannianMetric I M)
    (μ : Measure M) [IsFiniteMeasure μ]
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    sSup {r : ℝ | ∃ Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      (∫ y, g.inner y (Y y) (Y y) ∂μ) ≤ 1 ∧
        r = (∫ y, g.inner y (X y) (Y y) ∂μ) ^ 2} =
      ∫ y, g.inner y (X y) (X y) ∂μ :=
  (smoothFieldEnergy_isPosSemidef g μ).sSup_sq_pairing_unit_energy X

end RicciFlow.Geometry.Metric
