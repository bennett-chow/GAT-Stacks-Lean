/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ScalarH10OrderedTests
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.HilbertBoundedGraphOrder
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactH1ThresholdEnergy

/-! Weak maximum principle for intrinsic compact-test H1_0 domains. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Genuine compact-test comparison for a compact Lipschitz datum plus an
actual H1_0 perturbation, with no boundary continuity assumption. -/
theorem scalarH10_lipschitz_datum_ae_nonpos_of_compact_tests
    (g : SmoothRiemannianMetric I M) (U : Set M)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hcoercive : ∀ w ∈ scalarH10 g U,
      ‖w‖ ^ 2 ≤ C₀ * ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2)
    {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f)
    (ho : ∀ x ∉ U, f x ≤ 0)
    (v : TensorH1Compl g 0 0)
    (hv : (tensorH1ScalarLpNoncompact g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f)
    (u : scalarH10 g U)
    (hweak : ∀ T : SmoothCcTensorH1 g 0 0,
      tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U →
      (∀ x, 0 ≤ TensorRSField.scalar0 T.toCcTensor.toSection x) →
      ⟪tensorCovGradL2Compl g 0 0 (v + u),
        tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ ≤ 0) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, tensorH1ScalarLpNoncompact g (v + u) x ≤ 0 := by
  obtain ⟨W, C, hWn, hWs, hW0, hWlim⟩ :=
    exists_scalarH10_lipschitz_datum_positive_tests g U hf hc ho v hv u
  let P := scalarH10 g U
  let J : P →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    (tensorH1ScalarLpNoncompact g).comp P.subtypeL
  let D : P →L[ℝ] TensorL2 0 1 g := (tensorCovGradL2Compl g 0 0).comp P.subtypeL
  let K : TensorH1Compl g 0 0 := v + u
  let l : P →L[ℝ] ℝ := (innerSL ℝ (tensorCovGradL2Compl g 0 0 K)).comp D
  let V : ℕ → P := fun n => ⟨smoothToTensorH1Compl g 0 0 (W n),
    smooth_mem_scalarH10 g (hWs n)⟩
  have hUn (n : ℕ) : ‖V n‖ ≤ C := hWn n
  have hUl (n : ℕ) : l (V n) ≤ 0 := hweak (W n) (hWs n) (hW0 n)
  obtain ⟨w, hw, _, hwl⟩ :=
    Analysis.InnerProductSpace.exists_preimage_of_bounded_graph_limit_le J l V hUn hWlim hUl
  have hwae : (tensorH1ScalarLpNoncompact g w : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => max (tensorH1ScalarLpNoncompact g K x - 0) 0) := by
    change (J w : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] _
    rw [hw]
    simpa only [sub_zero, Function.comp_def, id_eq, K] using
      (LipschitzWith.id.max_const (0 : ℝ)).coeFn_compLp (max_self (0 : ℝ))
        (tensorH1ScalarLpNoncompact g K)
  have he := (tensorH1_positive_threshold_energy_le g K w (le_refl 0) hwae).trans hwl
  have hwzero : w = 0 := by
    have hnw := hcoercive w w.property
    change ‖w‖ ^ 2 ≤ C₀ * ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2 at hnw
    have hh : C₀ * ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hC₀ he
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
  have hj : tensorH1ScalarLpNoncompact g w = 0 := by rw [hwzero]; exact map_zero _
  rw [hj] at hwae
  filter_upwards [hwae, Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hx hz
  rw [hz, sub_zero] at hx
  exact (le_max_left _ _).trans_eq hx.symm
end DifferentialGeometry
