/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularAbsoluteValue
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularPositivePart
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactScalarH1Injective

/-! The positive-part energy inequality for the genuine annular Sobolev closure. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Absolute-value contraction yields the positive-part test inequality in
actual tensor derivative energy, with no supplied chain-rule assumption. -/
theorem annular_positive_part_energy_le (g : SmoothRiemannianMetric I M)
    (o : M) (u w : annularTensorH1Space g o)
    (hw : (tensorH1ScalarLpNoncompact g w : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => max (tensorH1ScalarLpNoncompact g u x) 0)) :
    ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2 ≤
      ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 w⟫_ℝ := by
  obtain ⟨z, hz, hzd, _⟩ := exists_annular_absolute_value g o u
  let J := tensorH1ScalarLpNoncompact g
  let D := tensorCovGradL2Compl g 0 0
  have hzeq : (z : TensorH1Compl g 0 0) = (2 : ℝ) • (w : TensorH1Compl g 0 0) - u := by
    apply tensorH1ScalarLpNoncompact_injective g
    rw [map_sub, map_smul]
    apply Lp.ext
    filter_upwards [hz, hw, Lp.coeFn_sub ((2 : ℝ) • J w) (J u),
      Lp.coeFn_smul (2 : ℝ) (J w)] with x hxz hxw hxsub hxsmul
    rw [hxz, hxsub]
    dsimp only [Pi.sub_apply]
    rw [hxsmul, Pi.smul_apply, smul_eq_mul, hxw]
    by_cases hx : 0 ≤ J u x
    · rw [max_eq_left hx, abs_of_nonneg hx]
      ring
    · rw [max_eq_right (le_of_not_ge hx), abs_of_nonpos (le_of_not_ge hx)]
      ring
  have hh : ‖(2 : ℝ) • D w - D u‖ ^ 2 ≤ ‖D u‖ ^ 2 := by
    have h : ‖D z‖ ≤ ‖D u‖ := hzd
    rw [hzeq, map_sub, map_smul] at h
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_left,
    real_inner_comm (D u) (D w)] at hh
  norm_num only [Real.norm_ofNat] at hh
  change ‖D w‖ ^ 2 ≤ ⟪D u, D w⟫_ℝ
  nlinarith
end DifferentialGeometry
