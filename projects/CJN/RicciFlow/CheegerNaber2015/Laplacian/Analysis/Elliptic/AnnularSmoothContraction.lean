/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.ScalarTensorSmoothComposition
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.HilbertBoundedGraphClosure

/-! Smooth scalar contractions preserve the actual closed annular H1 space. -/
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

/-- The scalar representative and tensor derivative recover the exact H1 norm. -/
theorem tensorH1_scalar_derivative_norm_sq (g : SmoothRiemannianMetric I M)
    (u : TensorH1Compl g 0 0) :
    ‖u‖ ^ 2 = ‖tensorH1ScalarLpNoncompact g u‖ ^ 2 +
      ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 := by
  rw [tensorH1Compl_norm_sq_components_noncompact]
  congr 1
  change _ = ‖tensorScalarToLpNoncompact g (TensorH1ComplToTensorL2 g 0 0 u)‖ ^ 2
  rw [tensorScalarToLpNoncompact_norm]

/-- Smooth Lipschitz scalar composition contracts both parts of the actual H1 norm. -/
theorem scalarTensorSmoothComp_norm_le [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : φ 0 = 0) {L : ℝ≥0} (hL : LipschitzWith L φ)
    (S : SmoothCcTensorH1 g 0 0) :
    ‖smoothToTensorH1Compl g 0 0 (scalarTensorSmoothComp g φ hφ hφ0 S)‖ ≤
      L * ‖smoothToTensorH1Compl g 0 0 S‖ := by
  let T := scalarTensorSmoothComp g φ hφ hφ0 S
  let A := tensorH1ScalarLpNoncompact g
  let B := tensorCovGradL2Compl g 0 0
  let u := smoothToTensorH1Compl g 0 0 S
  let v := smoothToTensorH1Compl g 0 0 T
  have hA : ‖A v‖ ≤ L * ‖A u‖ := by
    rw [scalarTensorSmoothComp_scalarLp g φ hφ hφ0 hL S]
    exact hL.norm_compLp_le hφ0 _
  have hB : ‖B v‖ ≤ L * ‖B u‖ := by
    dsimp only [B, u, v]
    rw [tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
      tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe]
    exact scalarTensorSmoothComp_derivative_norm_le g φ hφ hφ0 hL S
  have hu := tensorH1_scalar_derivative_norm_sq g u
  have hv := tensorH1_scalar_derivative_norm_sq g v
  change ‖v‖ ≤ (L : ℝ) * ‖u‖
  have hA2 : ‖A v‖ ^ 2 ≤ ((L : ℝ) * ‖A u‖) ^ 2 := by gcongr
  have hB2 : ‖B v‖ ^ 2 ≤ ((L : ℝ) * ‖B u‖) ^ 2 := by gcongr
  have hh : ‖v‖ ^ 2 ≤ ((L : ℝ) * ‖u‖) ^ 2 := by
    calc
      ‖v‖ ^ 2 = ‖A v‖ ^ 2 + ‖B v‖ ^ 2 := hv
      _ ≤ ((L : ℝ) * ‖A u‖) ^ 2 + ((L : ℝ) * ‖B u‖) ^ 2 := add_le_add hA2 hB2
      _ = (L : ℝ) ^ 2 * (‖A u‖ ^ 2 + ‖B u‖ ^ 2) := by ring
      _ = ((L : ℝ) * ‖u‖) ^ 2 := by rw [← hu]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hh

/-- A smooth normal contraction of any actual closed annular H1 element has an
actual preimage in that same space and the sharp derivative energy bound. -/
theorem exists_annular_smooth_contraction [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (o : M) (u : annularTensorH1Space g o)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0)
    {L : ℝ≥0} (hL : LipschitzWith L φ) :
    ∃ w : annularTensorH1Space g o,
      tensorH1ScalarLpNoncompact g w = hL.compLp hφ0 (tensorH1ScalarLpNoncompact g u) ∧
      ‖tensorCovGradL2Compl g 0 0 w‖ ≤ L * ‖tensorCovGradL2Compl g 0 0 u‖ := by
  classical
  let P := annularTensorH1Space g o
  let A : P →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    (tensorH1ScalarLpNoncompact g).comp P.subtypeL
  let B : P →L[ℝ] TensorL2 0 1 g := (tensorCovGradL2Compl g 0 0).comp P.subtypeL
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp u.property
  choose S hS hSv using hv
  have hSlim : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop
      (𝓝 (u : TensorH1Compl g 0 0)) := by
    have heq (n : ℕ) : smoothToTensorH1Compl g 0 0 (S n) = v n := hSv n
    simpa only [heq] using hvlim
  let U : ℕ → P := fun n => ⟨smoothToTensorH1Compl g 0 0 (S n),
    Submodule.le_topologicalClosure _ ⟨S n, hS n, rfl⟩⟩
  have hU : Tendsto U atTop (𝓝 u) := by exact tendsto_subtype_rng.mpr hSlim
  let T (n : ℕ) := scalarTensorSmoothComp g φ hφ hφ0 (S n)
  let W : ℕ → P := fun n => ⟨smoothToTensorH1Compl g 0 0 (T n),
    Submodule.le_topologicalClosure _ ⟨T n,
      scalarTensorSmoothComp_mem_annular g o φ hφ hφ0 (hS n), rfl⟩⟩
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
