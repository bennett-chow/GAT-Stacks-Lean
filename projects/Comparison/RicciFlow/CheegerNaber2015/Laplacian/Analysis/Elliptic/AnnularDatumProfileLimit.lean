/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularDatumSmoothContraction
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.LpNormalCompositionLimit

/-! Admissible limiting profiles for actual smooth annular data. -/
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

/-- A pointwise limit of uniformly Lipschitz smooth normal profiles preserves
the affine annular datum class, with sharp norm and derivative bounds. -/
theorem exists_annular_datum_profile_limit (g : SmoothRiemannianMetric I M)
    (o : M) (d : SmoothCcTensorH1 g 0 0) (u : annularTensorH1Space g o) {L : ℝ≥0}
    {φ : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hs : ∀ n, ContDiff ℝ ∞ (φ n)) (h0 : ∀ n, φ n 0 = 0)
    (hl : ∀ n, LipschitzWith L (φ n)) (hp : LipschitzWith L ψ) (hp0 : ψ 0 = 0)
    (hlim : ∀ t, Tendsto (fun n => φ n t) atTop (𝓝 (ψ t)))
    (hi : ∀ n x, x ∈ riemannianBallOf g o 1 →
      φ n (TensorRSField.scalar0 d.toCcTensor.toSection x) = 0)
    (ho : ∀ n x, x ∉ riemannianBallOf g o 2 →
      φ n (TensorRSField.scalar0 d.toCcTensor.toSection x) = 0) :
    ∃ w : annularTensorH1Space g o,
      tensorH1ScalarLpNoncompact g w = hp.compLp hp0
        (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 d + u)) ∧
      ‖tensorCovGradL2Compl g 0 0 w‖ ≤ L *
        ‖tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 d + u)‖ ∧
      ‖w‖ ≤ L * ‖smoothToTensorH1Compl g 0 0 d + (u : TensorH1Compl g 0 0)‖ := by
  classical
  let K := smoothToTensorH1Compl g 0 0 d + (u : TensorH1Compl g 0 0)
  let P := annularTensorH1Space g o
  let A : P →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    (tensorH1ScalarLpNoncompact g).comp P.subtypeL
  let B : P →L[ℝ] TensorL2 0 1 g := (tensorCovGradL2Compl g 0 0).comp P.subtypeL
  let J := tensorH1ScalarLpNoncompact g
  let D := tensorCovGradL2Compl g 0 0
  choose W hWA hWB using fun n => exists_annular_datum_smooth_contraction g o d u
    (φ n) (hs n) (h0 n) (hl n) (hi n) (ho n)
  have hW (n : ℕ) : ‖W n‖ ≤ (L : ℝ) * ‖K‖ := by
    have hA : ‖A (W n)‖ ≤ (L : ℝ) * ‖J K‖ := by
      change ‖tensorH1ScalarLpNoncompact g (W n)‖ ≤ _
      rw [hWA n]
      exact (hl n).norm_compLp_le (h0 n) _
    have hB : ‖B (W n)‖ ≤ (L : ℝ) * ‖D K‖ := hWB n
    have hA2 : ‖A (W n)‖ ^ 2 ≤ ((L : ℝ) * ‖J K‖) ^ 2 := by gcongr
    have hB2 : ‖B (W n)‖ ^ 2 ≤ ((L : ℝ) * ‖D K‖) ^ 2 := by gcongr
    have hu := tensorH1_scalar_derivative_norm_sq g K
    have hw := tensorH1_scalar_derivative_norm_sq g (W n)
    change ‖K‖ ^ 2 = ‖J K‖ ^ 2 + ‖D K‖ ^ 2 at hu
    change ‖W n‖ ^ 2 = ‖A (W n)‖ ^ 2 + ‖B (W n)‖ ^ 2 at hw
    have hh : ‖W n‖ ^ 2 ≤ ((L : ℝ) * ‖K‖) ^ 2 := by
      calc
        ‖W n‖ ^ 2 = ‖A (W n)‖ ^ 2 + ‖B (W n)‖ ^ 2 := hw
        _ ≤ ((L : ℝ) * ‖J K‖) ^ 2 + ((L : ℝ) * ‖D K‖) ^ 2 := add_le_add hA2 hB2
        _ = (L : ℝ) ^ 2 * (‖J K‖ ^ 2 + ‖D K‖ ^ 2) := by ring
        _ = ((L : ℝ) * ‖K‖) ^ 2 := by rw [← hu]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hh
  have hscalar : Tendsto (fun n => A (W n)) atTop (𝓝 (hp.compLp hp0 (J K))) := by
    have h := tendsto_compLp_of_normal_profiles hl h0 hp hp0 hlim (J K)
    have heq (n : ℕ) : A (W n) = (hl n).compLp (h0 n) (J K) := hWA n
    simpa only [heq] using h
  have hb (n : ℕ) : ‖B (W n)‖ ≤ (L : ℝ) * ‖D K‖ := hWB n
  obtain ⟨w, hw, hwn, hwb⟩ :=
    Analysis.InnerProductSpace.exists_preimage_of_bounded_graph_limit
      A B W hW hscalar (tendsto_const_nhds (x := (L : ℝ) * ‖D K‖)) hb
  exact ⟨w, hw, hwb, hwn⟩
end DifferentialGeometry
