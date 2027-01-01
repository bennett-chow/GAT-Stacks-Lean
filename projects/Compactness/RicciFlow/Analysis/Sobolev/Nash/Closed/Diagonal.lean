/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Kernel.DiagonalComparison
import RicciFlow.Analysis.Sobolev.Nash.Closed.KernelPairing
import DifferentialGeometry.Analysis.Heat.Kernel.Positivity

/-! # A local diagonal heat estimate gives the geometric Nash inequality -/
noncomputable section
open DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Diagonal heat control only on the original test support suffices for the
geometric Nash inequality, for any positive real half-dimension exponent. -/
theorem closed_nash_of_local_diagonal_bound (g : SmoothRiemannianMetric I M)
    (u : SmoothScalar g) {C p T : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (hT : 0 < T)
    (hdiag : ∀ t : ℝ, 0 < t → t ≤ T → ∀ x ∈ Function.support u.toFun,
      heatKernel g t x x ≤ C * t ^ (-p)) :
    (∫ x, u.toFun x ^ 2 ∂riemannianVolumeMeasure (I := I) (M := M) g) ^ (p + 1) ≤
      2 ^ (p + 1) * C *
        ((∫ x, normGradSqFun g u.toFun x ∂riemannianVolumeMeasure (I := I) (M := M) g) +
        (∫ x, u.toFun x ^ 2 ∂riemannianVolumeMeasure (I := I) (M := M) g) / T) ^ p *
        (∫ x, |u.toFun x| ∂riemannianVolumeMeasure (I := I) (M := M) g) ^ 2 := by
  apply closed_nash_of_local_heat_pairing g u (sq_nonneg _) hC hp hT
  intro t ht htT
  exact closed_heat_pairing_le_of_kernel_bound g u ht (by
    intro x hx y hy
    have hnn : 0 ≤ C * t ^ (-p) := mul_nonneg hC (Real.rpow_nonneg ht.le _)
    apply abs_le_of_sq_le_sq _ hnn
    calc
      _ ≤ heatKernel g t x x * heatKernel g t y y :=
        heatKernel_sq_le_diagonal_mul g ht x y
      _ ≤ (C * t ^ (-p)) * (C * t ^ (-p)) :=
        mul_le_mul (hdiag t ht htT x hx) (hdiag t ht htT y hy)
          (heatKernel_nonneg g ht y y) hnn
      _ = _ := (pow_two _).symm)
end RicciFlow.Analysis.Sobolev
