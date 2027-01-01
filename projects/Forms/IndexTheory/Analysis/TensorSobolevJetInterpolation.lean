import IndexTheory.Analysis.HomTensorSobolevAction
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.Interpolation
import DifferentialGeometry.Analysis.Sobolev.Embedding.Reverse.HebeyToHilbertSobolev
import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds
import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum

/-! # Covariant derivative bounds by low and high Sobolev norms -/

noncomputable section

open Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorMetric DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology

namespace IndexTheory.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable [NeZero (Module.finrank ℝ E)]

/-- Midpoint interpolation for the spectral Sobolev norm of a smooth tensor. -/
theorem ccTensorToHs_norm_sq_le (g : SmoothRiemannianMetric I M) (s n : ℕ)
    (S : SmoothCcTensor g 0 s) :
    ‖ccTensorToHs g s (n : ℝ) S‖ ^ 2 ≤
      ‖ccTensorToHs g s 0 S‖ * ‖ccTensorToHs g s ((2 * n : ℕ) : ℝ) S‖ := by
  have h := DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorHs.norm_inclusion_interpolation (g := g) (r := 0) (s := s)
    (a := 0) (b := ((2 * n : ℕ) : ℝ)) (θ := (1 / 2 : ℝ))
    (by positivity) (by norm_num) (by norm_num)
    (ccTensorToHs g s ((2 * n : ℕ) : ℝ) S)
  rw [tensorHsInclusion_ccTensorToHs, tensorHsInclusion_ccTensorToHs] at h
  have he : (1 - (1 / 2 : ℝ)) * 0 + 1 / 2 * ((2 * n : ℕ) : ℝ) = n := by
    push_cast
    ring
  rw [he, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  simpa only [mul_pow, Real.sq_sqrt (norm_nonneg _)] using hsq

/-- A pointwise covariant jet is bounded by the product of the low and high Sobolev norms.
The constant is uniform over the tensor and base point. -/
theorem exists_covariantDerivative_le_sobolev_product
    (g : SmoothRiemannianMetric I M) (s j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 s) (x : M),
      riemannianFiberNormSq g 0 (s + j) x
        ((iteratedCovGrad g 0 s j S).toSection x) ≤
      C * ‖ccTensorToHs g s 0 S‖ *
        ‖ccTensorToHs g s ((2 * (Module.finrank ℝ E / 2 + 1 + j) : ℕ) : ℝ) S‖ := by
  let k := Module.finrank ℝ E / 2 + 1
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 (s + j)
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g (s + j) k
  obtain ⟨C₂, hC₂, hgrad⟩ := ccGrad_le g s j k
  refine ⟨(C₀ * C₁ * C₂) ^ 2, sq_nonneg _, fun S x => ?_⟩
  let D := iteratedCovGrad g 0 s j S
  have hj : (∑ i ∈ Finset.range (k + 1), ‖iteratedCovGrad g 0 (s + j) i D‖) ≤
      C₁ * (C₂ * ‖ccTensorToHs g s ((k + j : ℕ) : ℝ) S‖) :=
    (hjet D).trans (mul_le_mul_of_nonneg_left (hgrad S) hC₁)
  have hsum := (Finset.sum_sq_le_sq_sum_of_nonneg
    (fun i (_ : i ∈ Finset.range (k + 1)) => norm_nonneg (iteratedCovGrad g 0 (s + j) i D))).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hj 2)
  have hp := hpoint D x
  change _ ≤ C₀ ^ 2 * ∑ i ∈ Finset.range (k + 1), ‖iteratedCovGrad g 0 (s + j) i D‖ ^ 2 at hp
  calc
    _ ≤ C₀ ^ 2 * (C₁ * (C₂ * ‖ccTensorToHs g s ((k + j : ℕ) : ℝ) S‖)) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    _ = (C₀ * C₁ * C₂) ^ 2 * ‖ccTensorToHs g s ((k + j : ℕ) : ℝ) S‖ ^ 2 := by ring
    _ ≤ (C₀ * C₁ * C₂) ^ 2 *
        (‖ccTensorToHs g s 0 S‖ * ‖ccTensorToHs g s ((2 * (k + j) : ℕ) : ℝ) S‖) :=
      mul_le_mul_of_nonneg_left (ccTensorToHs_norm_sq_le g s (k + j) S) (sq_nonneg _)
    _ = _ := by dsimp [k]; ring

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform fiber bounds control the zeroth spectral Sobolev norm. -/
theorem exists_sobolev_zero_le_uniform_fiber_bound
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 s) (A : ℝ), 0 ≤ A →
      (∀ x : M, riemannianFiberNormSq g 0 s x (S.toSection x) ≤ A ^ 2) →
      ‖ccTensorToHs g s 0 S‖ ≤ C * A := by
  let μ := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g
  let _ := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let V := (μ Set.univ).toReal
  refine ⟨Real.sqrt V, by positivity, fun S A hA hApt => ?_⟩
  have hsq : ‖S‖ ^ 2 ≤ V * A ^ 2 := by
    rw [SmoothCcTensor.norm_def,
      DifferentialGeometry.Analysis.Elliptic.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq]
    calc
      _ ≤ ∫ _ : M, A ^ 2 ∂μ := MeasureTheory.integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun x => riemannianFiberNormSq_nonneg g 0 s x _))
        (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall hApt)
      _ = _ := by rw [MeasureTheory.integral_const, smul_eq_mul]; rfl
  have hn : ‖S‖ ≤ Real.sqrt V * A := by
    apply le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ V from ENNReal.toReal_nonneg)]
    exact hsq
  have he : tensorHsZeroEquivL2 (tensorResolventL2_isCompactOperator g 0 s)
      (ccTensorToHs g s 0 S) = SmoothCcTensor.toL2 S := by
    apply (tensorResolventHilbertEigenbasisSigma
      (tensorResolventL2_isCompactOperator g 0 s)).repr.injective
    ext i
    change tensorL2Coeff _ _ i = tensorL2Coeff _ _ i
    rw [tensorHsZeroEquivL2_tensorL2Coeff, ccTensorToHs_coeff]
  have hn0 := (tensorHsZeroEquivL2
    (tensorResolventL2_isCompactOperator g 0 s)).norm_map (ccTensorToHs g s 0 S)
  rw [he, SmoothCcTensor.norm_toL2] at hn0
  rw [← hn0]
  exact hn

/-- Pointwise control together with a high Sobolev bound controls covariant jets,
uniformly over smooth tensors and base points. -/
theorem exists_covariantDerivative_le_uniform_mul_sobolev
    (g : SmoothRiemannianMetric I M) (s j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 s) (A : ℝ), 0 ≤ A →
      (∀ x : M, riemannianFiberNormSq g 0 s x (S.toSection x) ≤ A ^ 2) → ∀ x : M,
      riemannianFiberNormSq g 0 (s + j) x
        ((iteratedCovGrad g 0 s j S).toSection x) ≤
      C * A * ‖ccTensorToHs g s ((2 * (Module.finrank ℝ E / 2 + 1 + j) : ℕ) : ℝ) S‖ := by
  obtain ⟨C₀, hC₀, hlo⟩ := exists_sobolev_zero_le_uniform_fiber_bound g s
  obtain ⟨C₁, hC₁, hjet⟩ := exists_covariantDerivative_le_sobolev_product g s j
  refine ⟨C₁ * C₀, mul_nonneg hC₁ hC₀, fun S A hA hpt x => ?_⟩
  exact (hjet S x).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hlo S A hA hpt) hC₁) (norm_nonneg _)).trans_eq (by ring))

end IndexTheory.Analysis
