/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularDatumProfileLimit
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Calculus.SmoothPositiveProfile

/-! Positive threshold tests are admissible for actual ordered annular data. -/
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

/-- The positive part above a nonnegative threshold is a genuine annular test
when the actual compact smooth datum is below the threshold on both zero regions. -/
theorem exists_annular_datum_positive_part (g : SmoothRiemannianMetric I M)
    (o : M) (d : SmoothCcTensorH1 g 0 0) (u : annularTensorH1Space g o)
    {c : ℝ} (hc : 0 ≤ c)
    (hi : ∀ x ∈ riemannianBallOf g o 1, TensorRSField.scalar0 d.toCcTensor.toSection x ≤ c)
    (ho : ∀ x ∉ riemannianBallOf g o 2, TensorRSField.scalar0 d.toCcTensor.toSection x ≤ c) :
    ∃ w : annularTensorH1Space g o,
      (tensorH1ScalarLpNoncompact g w : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => max (tensorH1ScalarLpNoncompact g
          (smoothToTensorH1Compl g 0 0 d + u) x - c) 0) ∧
      ‖tensorCovGradL2Compl g 0 0 w‖ ≤
        ‖tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 d + u)‖ ∧
      ‖w‖ ≤ ‖smoothToTensorH1Compl g 0 0 d + (u : TensorH1Compl g 0 0)‖ := by
  have ht : LipschitzWith 1 (fun t : ℝ => t - c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_sub_right, NNReal.coe_one, one_mul, le_refl]
  have hp : LipschitzWith 1 (fun t : ℝ => max (t - c) 0) := ht.max_const 0
  have hp0 : max ((0 : ℝ) - c) 0 = 0 := max_eq_right (by linarith)
  have hε (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨w, hw, hwd, hwn⟩ := exists_annular_datum_profile_limit g o d u
    (fun n => (Real.smoothPositiveProfile_contDiff (1 / ((n : ℝ) + 1))).comp
      (contDiff_id.sub contDiff_const))
    (fun n => Real.smoothPositiveProfile_eq_zero (hε n) (by linarith : 0 - c ≤ 0))
    (fun n => by simpa only [one_mul, Function.comp_def, id_eq] using
      (Real.smoothPositiveProfile_lipschitz (1 / ((n : ℝ) + 1))).comp ht)
    hp hp0 (fun t => Real.smoothPositiveProfile_tendsto (t - c))
    (fun n x hx => Real.smoothPositiveProfile_eq_zero (hε n) (sub_nonpos.mpr (hi x hx)))
    (fun n x hx => Real.smoothPositiveProfile_eq_zero (hε n) (sub_nonpos.mpr (ho x hx)))
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [hw]
    exact hp.coeFn_compLp hp0 _
  · simpa only [NNReal.coe_one, one_mul] using hwd
  · simpa only [NNReal.coe_one, one_mul] using hwn
end DifferentialGeometry
