/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Integration
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Defs
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar

/-!
# Euclidean normalization of canonical parametric density

The canonical model Haar measure may differ from the volume of a fixed
Euclidean inner product. Its exact scalar factor converts paramDensity to the
actual orthonormal Gram determinant and converts the canonical area formula
to standard Euclidean volume without changing the target Riemannian measure.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `modelHaarScalarFactor_mul_paramDensity` from
`modelHaarScalarFactor_mul_chartDensity` in `Analysis/Integration/Measure/ModelHaar.lean`. Changes:
a parametrisation `Ψ` in place of a chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact correction from canonical paramDensity/modelHaar to the Gram
formula in an actual orthonormal Euclidean basis and standard volume. -/
theorem modelHaarScalarFactor_mul_paramDensity
    (g : SmoothRiemannianMetric I M) (Ψ : E → M) (v : E)
    (b : OrthonormalBasis ι ℝ E) :
    (Measure.addHaarScalarFactor (modelHaar (E := E)) volume : ℝ) *
        paramDensity g Ψ v =
      Real.sqrt (Matrix.of fun i j => g.inner (Ψ v)
        (mfderiv 𝓘(ℝ, E) I Ψ v (b i))
        (mfderiv 𝓘(ℝ, E) I Ψ v (b j))).det := by
  let L : E →L[ℝ] TangentSpace I (Ψ v) :=
    (mfderiv 𝓘(ℝ, E) I Ψ v).comp
      (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) v).symm.toContinuousLinearMap
  let B : LinearMap.BilinForm ℝ E := (g.inner (Ψ v)).toBilinForm.comp L.toLinearMap L.toLinearMap
  have h := modelHaarScalarFactor_mul_sqrt_det_toMatrix B b
  have hm : LinearMap.BilinForm.toMatrix (chartModelBasis E) B =
      paramGramMatrix g Ψ v := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, paramGramMatrix_apply]
    rfl
  have hb : LinearMap.BilinForm.toMatrix b.toBasis B =
      Matrix.of (fun i j => g.inner (Ψ v) (L (b i)) (L (b j))) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [hm, hb] at h
  exact h

/-- The canonical Riemannian measure pulls back using the actual Gram matrix
in an orthonormal basis and standard Euclidean volume. -/
theorem map_volume_withDensity_orthonormalGram
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (Ψ : E → M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {U K : Set E} (hU : IsOpen U) (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hΨ : ContMDiffOn 𝓘(ℝ, E) I 1 Ψ U) (hinj : Set.InjOn Ψ K) :
    Measure.map Ψ ((volume.restrict K).withDensity (fun v => ENNReal.ofReal
      (Real.sqrt (Matrix.of fun i j => g.inner (Ψ v)
        (mfderiv 𝓘(ℝ, E) I Ψ v (b i))
        (mfderiv 𝓘(ℝ, E) I Ψ v (b j))).det))) =
      (riemannianVolumeMeasure (I := I) (M := M) g).restrict (Ψ '' K) := by
  rw [← map_withDensity_paramDensity g hU hK hKU hΨ hinj,
    modelHaar_eq_det_smul_volume b, Measure.restrict_smul,
    withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  congr 1
  funext v
  change ENNReal.ofReal _ = ENNReal.ofReal _ * ENNReal.ofReal _
  rw [← modelHaarScalarFactor_mul_paramDensity g Ψ v b,
    modelHaar_addHaarScalarFactor_eq_abs_det b, ENNReal.ofReal_mul (abs_nonneg _)]

end DifferentialGeometry.Integral.Measure
