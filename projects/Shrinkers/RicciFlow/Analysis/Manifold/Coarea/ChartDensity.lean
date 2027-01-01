/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.GradientDensity
import DifferentialGeometry.Analysis.Integration.Measure.ChartIntegral
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar

/-! # Euclidean-normalized actual Riemannian chart integration -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Manifold Bundle Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Manifold.Coarea

private local instance (k : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin k)) := borel _
private local instance (k : ℕ) : BorelSpace (EuclideanSpace ℝ (Fin k)) := ⟨rfl⟩

section
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Coordinate volume density using the actual Euclidean basis. This absorbs
the pinned chart-model Haar normalization, rather than assuming it is one. -/
def euclideanChartDensity (g : SmoothRiemannianMetric I M) (α x : M) : ℝ :=
  Real.sqrt (Matrix.of fun i j : Fin n => g.inner x
    ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) α).symmL ℝ x
      (EuclideanSpace.single i 1))
    ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) α).symmL ℝ x
      (EuclideanSpace.single j 1))).det

/-- The exact conversion from the pinned model Haar density to Euclidean
Lebesgue density. -/
theorem euclideanChartDensity_eq (g : SmoothRiemannianMetric I M) (α x : M) :
    euclideanChartDensity g α x =
      (Measure.addHaarScalarFactor (modelHaar (E := EuclideanSpace ℝ (Fin n))) volume : ℝ) *
        chartDensity g α x := by
  symm
  simpa only [euclideanChartDensity, EuclideanSpace.basisFun_apply] using
    modelHaarScalarFactor_mul_chartDensity g α x (EuclideanSpace.basisFun (Fin n) ℝ)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A chart-supported input integrates against the actual Riemannian volume
using the Euclidean-normalized coordinate density. -/
theorem integral_eq_euclideanChartDensity [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M) {f : M → ℝ}
    (hf : HasCompactSupport f) (hs : tsupport f ⊆ (chartAt H α).source)
    (hm : AEStronglyMeasurable f (chartLocalMeasure g α)) :
    (∫ x, f x ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y in (extChartAt I α).target,
        euclideanChartDensity g α ((extChartAt I α).symm y) * f ((extChartAt I α).symm y) := by
  rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset g α hf hs hm,
    (modelHaar (E := EuclideanSpace ℝ (Fin n))).isAddLeftInvariant_eq_smul volume,
    Measure.restrict_smul, integral_smul_nnreal_measure]
  change (Measure.addHaarScalarFactor (modelHaar (E := EuclideanSpace ℝ (Fin n))) volume : ℝ) *
    (∫ y in (extChartAt I α).target, chartDensity g α ((extChartAt I α).symm y) *
      f ((extChartAt I α).symm y) ∂volume) = _
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
  intro y _
  dsimp only
  rw [euclideanChartDensity_eq, mul_assoc]

end

section
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
open DifferentialGeometry.Geometry.Operator

/-- In an actual chart adapted to the scalar function, the Euclidean-normalized
volume density is the tangential Gram density divided by the actual gradient
norm. Every basis vector is the derivative of the same inverse chart. -/
theorem euclideanChartDensity_eq_level_density_div_gradient_norm
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (α x : M)
    (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace I) α).baseSet)
    (hhead : mvfderiv (I := I) f x
      ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace I) α).symmL ℝ x
        (EuclideanSpace.single 0 1)) = 1)
    (htail : ∀ i : Fin n, mvfderiv (I := I) f x
      ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace I) α).symmL ℝ x
        (EuclideanSpace.single i.succ 1)) = 0) :
    euclideanChartDensity g α x =
      Real.sqrt (Matrix.of fun i j : Fin n => g.inner x
        ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace I) α).symmL ℝ x
          (EuclideanSpace.single i.succ 1))
        ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace I) α).symmL ℝ x
          (EuclideanSpace.single j.succ 1))).det /
        Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) := by
  let T := trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace I) α
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.map
    (T.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv
  have hb (i : Fin (n + 1)) : b i = T.symmL ℝ x (EuclideanSpace.single i 1) := by
    simp only [b, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      Trivialization.symm_continuousLinearEquivAt_eq]
  have hh : mvfderiv (I := I) f x (b 0) = 1 := by rw [hb]; exact hhead
  have ht (i : Fin n) : mvfderiv (I := I) f x (b i.succ) = 0 := by rw [hb]; exact htail i
  simpa only [euclideanChartDensity, hb] using
    sqrt_gram_det_eq_level_density_div_gradient_norm g f x b hh ht

end
end RicciFlow.Analysis.Manifold.Coarea
