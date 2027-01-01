/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularNormalProfileLimit
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Calculus.SmoothPositiveProfile
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.LpNormalCompositionLimit

/-! The actual closed annular H1 space is stable under positive parts. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Positive part preserves the actual annular closure and does not increase
its derivative energy or H1 norm. No regularity of the metric spheres is assumed. -/
theorem exists_annular_positive_part (g : SmoothRiemannianMetric I M)
    (o : M) (u : annularTensorH1Space g o) :
    ∃ w : annularTensorH1Space g o,
      (tensorH1ScalarLpNoncompact g w : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => max (tensorH1ScalarLpNoncompact g u x) 0) ∧
      ‖tensorCovGradL2Compl g 0 0 w‖ ≤ ‖tensorCovGradL2Compl g 0 0 u‖ ∧ ‖w‖ ≤ ‖u‖ := by
  have hp : LipschitzWith 1 (fun t : ℝ => max t 0) := LipschitzWith.id.max_const 0
  have hp0 : max (0 : ℝ) 0 = 0 := max_self _
  obtain ⟨w, hw, hwd, hwn⟩ := exists_annular_normal_profile_limit g o u
    (fun n => Real.smoothPositiveProfile_contDiff (1 / ((n : ℝ) + 1)))
    (fun n => Real.smoothPositiveProfile_eq_zero
      (by positivity : 0 < 1 / ((n : ℝ) + 1)) le_rfl)
    (fun n => Real.smoothPositiveProfile_lipschitz (1 / ((n : ℝ) + 1)))
    hp hp0 Real.smoothPositiveProfile_tendsto
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [hw]
    exact hp.coeFn_compLp hp0 _
  · simpa only [NNReal.coe_one, one_mul] using hwd
  · simpa only [NNReal.coe_one, one_mul] using hwn
end DifferentialGeometry
