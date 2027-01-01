/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.Nash.Closed.Diagonal
import RicciFlow.Analysis.Sobolev.Nash.SupportVolume
import RicciFlow.Analysis.Sobolev.Nash.SupportEnergy

/-! # The relative support-volume energy bound from local diagonal heat control -/
noncomputable section
open DifferentialGeometry MeasureTheory Set
open scoped Manifold ContDiff
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A relative Faber-Krahn energy inequality with the measure of the retained
support region. No total cap volume enters the coefficient. -/
theorem closed_support_energy_of_local_diagonal_bound (g : SmoothRiemannianMetric I M)
    (u : SmoothScalar g) {S : Set M} (hS : MeasurableSet S)
    (hsupp : Function.support u.toFun ⊆ S)
    {C p T : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (hT : 0 < T)
    (hdiag : ∀ t : ℝ, 0 < t → t ≤ T → ∀ x ∈ Function.support u.toFun,
      heatKernel g t x x ≤ C * t ^ (-p)) :
    (∫ x, u.toFun x ^ 2 ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤
      (2 ^ (p + 1) * C * (riemannianVolumeMeasure (I := I) (M := M) g).real S) ^ p⁻¹ *
        ((∫ x, normGradSqFun g u.toFun x ∂riemannianVolumeMeasure (I := I) (M := M) g) +
        (∫ x, u.toFun x ^ 2 ∂riemannianVolumeMeasure (I := I) (M := M) g) / T) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hA : 0 ≤ ∫ x, u.toFun x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hE : 0 ≤ ∫ x, normGradSqFun g u.toFun x ∂μ :=
    integral_nonneg (normGradSqFun_nonneg g u.toFun)
  exact support_energy_of_nash hA (add_nonneg hE (div_nonneg hA hT.le))
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hC) (measureReal_nonneg) hp
    (closed_nash_of_local_diagonal_bound g u hC hp hT hdiag)
    (integral_abs_sq_le_support_volume u.memLp_two hS (measure_ne_top μ S) hsupp)
end RicciFlow.Analysis.Sobolev
