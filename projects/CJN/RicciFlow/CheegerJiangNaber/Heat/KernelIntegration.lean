/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Heat.Kernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Translation from integration against the heat distribution to its actual
Riemannian density. -/

noncomputable section
open Manifold MeasureTheory Filter
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integration against the heat distribution equals integration against its
positive Riemannian density. Integrability claims remain separate. -/
theorem PositiveHeatKernel.integral_kernelMeasure (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x : M) (F : M → ℝ) :
    (∫ y, F y ∂kernelMeasure g K.density t x) =
      ∫ y, F y * K.density t x y ∂riemannianVolumeMeasure I M g := by
  rw [kernelMeasure, integral_withDensity_eq_integral_toReal_smul
    ((K.measurable_density ht x).ennreal_ofReal)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    change (ENNReal.ofReal (K.density t x y)).toReal * F y = F y * K.density t x y
    rw [ENNReal.toReal_ofReal (K.positive t ht x y).le, mul_comm])

end CheegerJiangNaber
