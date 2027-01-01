/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Heat.Kernel.Semigroup
import DifferentialGeometry.Analysis.Heat.Kernel.Regularity

/-! # Cauchy-Schwarz for the actual closed heat kernel -/
noncomputable section
open DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual heat kernel is controlled by its diagonal values at the same time.
This uses the half-time convolution law and Hilbert-space Cauchy-Schwarz. -/
theorem heatKernel_sq_le_diagonal_mul (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    heatKernel g t x y ^ 2 ≤ heatKernel g t x x * heatKernel g t y y := by
  let f (x : M) : SmoothScalar g :=
    ⟨fun z => heatKernel g (t / 2) z x, heatKernel_left_contMDiff g (half_pos ht) x⟩
  have hinner (x y : M) : ⟪smoothToLp g (f x), smoothToLp g (f y)⟫_ℝ =
      heatKernel g t x y := by
    rw [smoothToLp_inner_eq_integral_mul]
    change (∫ z, heatKernel g (t / 2) z x * heatKernel g (t / 2) z y
      ∂riemannianVolumeMeasure (I := I) (M := M) g) = _
    calc
      _ = ∫ z, heatKernel g (t / 2) x z * heatKernel g (t / 2) z y
          ∂riemannianVolumeMeasure (I := I) (M := M) g := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          dsimp only
          rw [heatKernel_symm g (t / 2) z x]
      _ = heatKernel g (t / 2 + t / 2) x y :=
        heatKernel_convolution g (half_pos ht) (half_pos ht) x y
      _ = _ := by rw [add_halves]
  have h := real_inner_mul_inner_self_le (smoothToLp g (f x)) (smoothToLp g (f y))
  simpa only [hinner, pow_two] using h
end RicciFlow.Analysis.Heat
