/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularNormalProfileLimit
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Calculus.SmoothPositiveProfile

/-! Absolute value is an energy contraction on the actual annular H1 space. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace Real

/-- Smooth absolute-value normalizations converge to absolute value. -/
theorem smoothAbs_normalized_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ => smoothAbs (1 / ((n : ℝ) + 1)) t -
      smoothAbs (1 / ((n : ℝ) + 1)) 0) atTop (𝓝 |t|) := by
  have hb (n : ℕ) : abs ((smoothAbs (1 / ((n : ℝ) + 1)) t -
      smoothAbs (1 / ((n : ℝ) + 1)) 0) - |t|) ≤ 2 * (1 / ((n : ℝ) + 1)) := by
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have ht := smoothAbs.sub_abs_mem_Icc hε t
    have hz := smoothAbs.sub_abs_mem_Icc hε 0
    rw [abs_zero, sub_zero] at hz
    exact abs_le.mpr ⟨by linarith [ht.1, hz.2], by linarith [ht.2, hz.1]⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hl : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => by simpa only [Real.norm_eq_abs] using hb n) hl
end Real
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Absolute value preserves the genuine annular closure and contracts energy. -/
theorem exists_annular_absolute_value (g : SmoothRiemannianMetric I M)
    (o : M) (u : annularTensorH1Space g o) :
    ∃ w : annularTensorH1Space g o,
      (tensorH1ScalarLpNoncompact g w : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => |tensorH1ScalarLpNoncompact g u x|) ∧
      ‖tensorCovGradL2Compl g 0 0 w‖ ≤ ‖tensorCovGradL2Compl g 0 0 u‖ ∧ ‖w‖ ≤ ‖u‖ := by
  have hp : LipschitzWith 1 (abs : ℝ → ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y
  obtain ⟨w, hw, hwd, hwn⟩ := exists_annular_normal_profile_limit g o u
    (fun n => (Real.smoothAbs.contDiff (1 / ((n : ℝ) + 1))).sub contDiff_const)
    (fun _ => sub_self _)
    (fun n => LipschitzWith.of_dist_le_mul (fun x y => by
      simpa only [dist_sub_right] using
        (Real.smoothAbs.lipschitzWith (1 / ((n : ℝ) + 1))).dist_le_mul x y))
    hp abs_zero Real.smoothAbs_normalized_tendsto
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [hw]
    exact hp.coeFn_compLp abs_zero _
  · simpa only [NNReal.coe_one, one_mul] using hwd
  · simpa only [NNReal.coe_one, one_mul] using hwn
end DifferentialGeometry
