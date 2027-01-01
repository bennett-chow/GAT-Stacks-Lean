/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularSmoothContraction

/-! Admissible smooth compositions of genuine annular H1 data. -/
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

/-- Smooth profile tests of a datum plus an annular H1 element are actually
admissible when the profile annihilates the datum on the two zero regions. -/
theorem exists_annular_datum_smooth_contraction (g : SmoothRiemannianMetric I M)
    (o : M) (d : SmoothCcTensorH1 g 0 0) (u : annularTensorH1Space g o)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0)
    {L : ℝ≥0} (hL : LipschitzWith L φ)
    (hi : ∀ x ∈ riemannianBallOf g o 1, φ (TensorRSField.scalar0 d.toCcTensor.toSection x) = 0)
    (ho : ∀ x ∉ riemannianBallOf g o 2, φ (TensorRSField.scalar0 d.toCcTensor.toSection x) = 0) :
    ∃ w : annularTensorH1Space g o,
      tensorH1ScalarLpNoncompact g w = hL.compLp hφ0
        (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 d + u)) ∧
      ‖tensorCovGradL2Compl g 0 0 w‖ ≤ L *
        ‖tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 d + u)‖ := by
  classical
  let P := annularTensorH1Space g o
  let A : P →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    (tensorH1ScalarLpNoncompact g).comp P.subtypeL
  let B : P →L[ℝ] TensorL2 0 1 g := (tensorCovGradL2Compl g 0 0).comp P.subtypeL
  let K := smoothToTensorH1Compl g 0 0 d + (u : TensorH1Compl g 0 0)
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp u.property
  choose S hS hSv using hv
  have hSlim : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop
      (𝓝 (u : TensorH1Compl g 0 0)) := by
    have heq (n : ℕ) : smoothToTensorH1Compl g 0 0 (S n) = v n := hSv n
    simpa only [heq] using hvlim
  let U : ℕ → TensorH1Compl g 0 0 := fun n => smoothToTensorH1Compl g 0 0 (d + S n)
  have hU : Tendsto U atTop (𝓝 K) := by
    simpa only [U, map_add] using hSlim.const_add (smoothToTensorH1Compl g 0 0 d)
  let T (n : ℕ) := scalarTensorSmoothComp g φ hφ hφ0 (d + S n)
  have hT (n : ℕ) : T n ∈ annularTensorTests g o := by
    change Function.support _ ⊆ _ ∧ EqOn _ _ _
    have heq : TensorRSField.scalar0 (T n).toCcTensor.toSection = fun x =>
        φ (TensorRSField.scalar0 d.toCcTensor.toSection x +
          TensorRSField.scalar0 (S n).toCcTensor.toSection x) := by
      rw [scalarTensorSmoothComp_scalar, SmoothCcTensorH1.toCcTensor_add,
        SmoothCcTensor.toSection_add, TensorRSField.scalar0_add]
      rfl
    rw [heq]
    constructor
    · intro x hx
      by_contra hxo
      have hz : TensorRSField.scalar0 (S n).toCcTensor.toSection x = 0 := by
        by_contra h
        exact hxo ((hS n).1 h)
      apply hx
      dsimp only
      rw [hz, add_zero, ho x hxo]
    · intro x hxi
      dsimp only
      rw [(hS n).2 hxi, add_zero, hi x hxi]
  let W : ℕ → P := fun n => ⟨smoothToTensorH1Compl g 0 0 (T n),
    Submodule.le_topologicalClosure _ ⟨T n, hT n, rfl⟩⟩
  obtain ⟨C, hC⟩ := hU.cauchySeq.isBounded_range.exists_norm_le
  have hW (n : ℕ) : ‖W n‖ ≤ (L : ℝ) * C :=
    (scalarTensorSmoothComp_norm_le g φ hφ hφ0 hL (d + S n)).trans
      (mul_le_mul_of_nonneg_left (hC (U n) (mem_range_self n)) L.coe_nonneg)
  have hscalar : Tendsto (fun n => A (W n)) atTop
      (𝓝 (hL.compLp hφ0 (tensorH1ScalarLpNoncompact g K))) := by
    have hh := (hL.continuous_compLp hφ0).continuousAt.tendsto.comp
      ((tensorH1ScalarLpNoncompact g).continuous.continuousAt.tendsto.comp hU)
    change Tendsto (fun n => tensorH1ScalarLpNoncompact g
      (smoothToTensorH1Compl g 0 0 (scalarTensorSmoothComp g φ hφ hφ0 (d + S n))))
        atTop (𝓝 (hL.compLp hφ0 (tensorH1ScalarLpNoncompact g K)))
    simp_rw [scalarTensorSmoothComp_scalarLp g φ hφ hφ0 hL]
    exact hh
  have hb (n : ℕ) : ‖B (W n)‖ ≤ (L : ℝ) * ‖tensorCovGradL2Compl g 0 0 (U n)‖ := by
    change ‖tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 (T n))‖ ≤
      (L : ℝ) * ‖tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 (d + S n))‖
    rw [tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
      tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact scalarTensorSmoothComp_derivative_norm_le g φ hφ hφ0 hL (d + S n)
  have ha := ((tensorCovGradL2Compl g 0 0).continuous.continuousAt.tendsto.comp hU).norm.const_mul
    (L : ℝ)
  obtain ⟨w, hw, _, hBw⟩ := Analysis.InnerProductSpace.exists_preimage_of_bounded_graph_limit
    A B W hW hscalar ha hb
  exact ⟨w, hw, hBw⟩
end DifferentialGeometry
