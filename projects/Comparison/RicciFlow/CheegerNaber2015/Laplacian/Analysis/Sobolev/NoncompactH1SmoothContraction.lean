/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularSmoothContraction

/-! Normal contractions on the full noncompact scalar tensor H1 completion. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smooth normal contraction of any canonical scalar H1 element has an
actual preimage in the same completion and the sharp derivative energy bound. -/
theorem exists_tensorH1_smooth_contraction [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (u : TensorH1Compl g 0 0)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0)
    {L : ℝ≥0} (hL : LipschitzWith L φ) :
    ∃ w : TensorH1Compl g 0 0,
      tensorH1ScalarLpNoncompact g w = hL.compLp hφ0 (tensorH1ScalarLpNoncompact g u) ∧
      ‖tensorCovGradL2Compl g 0 0 w‖ ≤ L * ‖tensorCovGradL2Compl g 0 0 u‖ := by
  classical
  let P := TensorH1Compl g 0 0
  let A : P →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    tensorH1ScalarLpNoncompact g
  let B : P →L[ℝ] TensorL2 0 1 g := tensorCovGradL2Compl g 0 0
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_smoothToTensorH1Compl g 0 0 u)
  choose S hSv using hv
  have hSlim : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop
      (𝓝 (u : TensorH1Compl g 0 0)) := by
    have heq (n : ℕ) : smoothToTensorH1Compl g 0 0 (S n) = v n := hSv n
    simpa only [heq] using hvlim
  let U : ℕ → P := fun n => smoothToTensorH1Compl g 0 0 (S n)
  have hU : Tendsto U atTop (𝓝 u) := hSlim
  let T (n : ℕ) := scalarTensorSmoothComp g φ hφ hφ0 (S n)
  let W : ℕ → P := fun n => smoothToTensorH1Compl g 0 0 (T n)
  obtain ⟨C, hC⟩ := hU.cauchySeq.isBounded_range.exists_norm_le
  have hW (n : ℕ) : ‖W n‖ ≤ (L : ℝ) * C :=
    (scalarTensorSmoothComp_norm_le g φ hφ hφ0 hL (S n)).trans
      (mul_le_mul_of_nonneg_left (hC (U n) (mem_range_self n)) L.coe_nonneg)
  have hscalar : Tendsto (fun n => A (W n)) atTop (𝓝 (hL.compLp hφ0 (A u))) := by
    have hh := (hL.continuous_compLp hφ0).continuousAt.tendsto.comp
      (A.continuous.continuousAt.tendsto.comp hU)
    change Tendsto (fun n => tensorH1ScalarLpNoncompact g
      (smoothToTensorH1Compl g 0 0 (scalarTensorSmoothComp g φ hφ hφ0 (S n))))
        atTop (𝓝 (hL.compLp hφ0 (A u)))
    simp_rw [scalarTensorSmoothComp_scalarLp g φ hφ hφ0 hL]
    exact hh
  have hb (n : ℕ) : ‖B (W n)‖ ≤ (L : ℝ) * ‖B (U n)‖ := by
    change ‖tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 (T n))‖ ≤
      (L : ℝ) * ‖tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 (S n))‖
    rw [tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
      tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact scalarTensorSmoothComp_derivative_norm_le g φ hφ hφ0 hL (S n)
  have ha := (B.continuous.continuousAt.tendsto.comp hU).norm.const_mul (L : ℝ)
  obtain ⟨w, hw, _, hBw⟩ := Analysis.InnerProductSpace.exists_preimage_of_bounded_graph_limit
    A B W hW hscalar ha hb
  exact ⟨w, hw, hBw⟩
end DifferentialGeometry
