/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantMetricCore
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.LaplacianNorm

/-!
# Metric independence of integer covariant Sobolev orders

The identity on smooth tensors is bounded at the same Sobolev order for two
smooth metrics. The low orders use the volume comparison and the difference
of connections. The induction uses the complete geometric rough Laplacian,
already realized as a bounded operator on the reference scale.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurck DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open RicciFlow.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- Order-zero spectral Sobolev norm equals the geometric tensor L² norm. -/
theorem norm_ccTensorToHs_zero (g : SmoothRiemannianMetric I M)
    (s : ℕ) (T : SmoothCcTensor g 0 s) : ‖ccTensorToHs g s 0 T‖ = ‖T‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [ccToHs_norm_sq]
  simpa only [rawTensorConnLapIter_zero, SmoothCcTensor.norm_toL2, mul_zero,
    pow_zero, one_mul, tensorSobolevWeight_zero] using (rawIter_tsum g s 0 T).symm

private theorem norm_h1_metric_le (q g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : SmoothCcTensor q 0 s,
      ‖ccTensorToHs g s 1 (tensorCoreMetricEquiv q g 0 s T)‖ ≤
        C * ‖ccTensorToHs q s 1 T‖ := by
  obtain ⟨Cg, hCg, hg⟩ := hs_le_jet g s 1
  obtain ⟨Cq, hCq, hq⟩ := hsJet_le q s 1
  rw [show ((1 : ℕ) : ℝ) = 1 by norm_num] at hg hq
  obtain ⟨C0, hC0, h0⟩ := exists_norm_tensorCoreMetricEquiv_le q g s
  obtain ⟨C1, hC1, h1⟩ := exists_norm_tensorCoreMetricEquiv_le q g (s + 1)
  let B := covariantDifferenceCoefficient q g s
  let β := ‖appHs q s (s + 1) 0 B‖
  have hβ : 0 ≤ β := norm_nonneg _
  refine ⟨Cg * (C0 * Cq + C1 * (Cq + β * Cq)), by positivity, fun T => ?_⟩
  let N := ‖ccTensorToHs q s 1 T‖
  have hjet : ‖T‖ + ‖covGrad q 0 s T‖ ≤ Cq * N := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.cast_ofNat, Nat.add_zero] using hq T
  have hmass : ‖T‖ ≤ Cq * N := le_trans (le_add_of_nonneg_right (norm_nonneg _)) hjet
  have hgrad : ‖covGrad q 0 s T‖ ≤ Cq * N :=
    le_trans (le_add_of_nonneg_left (norm_nonneg _)) hjet
  have hB : ‖operatorFieldApply q s (s + 1) B T‖ ≤ β * (Cq * N) := by
    have hop := (appHs q s (s + 1) 0 B).le_opNorm (ccTensorToHs q s ((0 : ℕ) : ℝ) T)
    rw [appHs_apply_ccTensorToHs] at hop
    change ‖ccTensorToHs q (s + 1) ((0 : ℕ) : ℝ)
      (operatorFieldApply q s (s + 1) B T)‖ ≤ β * ‖ccTensorToHs q s ((0 : ℕ) : ℝ) T‖ at hop
    rw [show ((0 : ℕ) : ℝ) = 0 by norm_num, norm_ccTensorToHs_zero,
      norm_ccTensorToHs_zero] at hop
    exact hop.trans (mul_le_mul_of_nonneg_left hmass hβ)
  let S := tensorCoreMetricEquiv q g 0 s T
  have hS : ‖S‖ ≤ C0 * (Cq * N) :=
    (h0 T).trans (mul_le_mul_of_nonneg_left hmass hC0)
  have hDS : ‖covGrad g 0 s S‖ ≤ C1 * ((Cq + β * Cq) * N) := by
    have h := h1 (tensorCoreMetricEquiv g q 0 (s + 1) (covGrad g 0 s S))
    change ‖covGrad g 0 s S‖ ≤ C1 *
      ‖tensorCoreMetricEquiv g q 0 (s + 1) (covGrad g 0 s S)‖ at h
    rw [tensorCoreMetricEquiv_covGrad] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hC1
    exact (norm_add_le _ _).trans ((add_le_add hgrad hB).trans_eq (by ring))
  have hSjet : ‖ccTensorToHs g s 1 S‖ ≤ Cg * (‖S‖ + ‖covGrad g 0 s S‖) := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.cast_ofNat, Nat.add_zero] using hg S
  exact hSjet.trans ((mul_le_mul_of_nonneg_left (add_le_add hS hDS) hCg).trans_eq
    (by ring))

/-- Changing the reference metric preserves each nonnegative integer Sobolev
order of a covariant tensor. The comparison constant is independent of the
input section, and the underlying tensor field is unchanged. -/
theorem exists_norm_ccTensorToHs_metric_le (q g : SmoothRiemannianMetric I M)
    (s n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : SmoothCcTensor q 0 s,
      ‖ccTensorToHs g s (n : ℝ) (tensorCoreMetricEquiv q g 0 s T)‖ ≤
        C * ‖ccTensorToHs q s (n : ℝ) T‖ := by
  induction n using Nat.twoStepInduction with
  | zero =>
    obtain ⟨C, hC, hc⟩ := exists_norm_tensorCoreMetricEquiv_le q g s
    refine ⟨C, hC, fun T => ?_⟩
    rw [show ((0 : ℕ) : ℝ) = 0 by norm_num, norm_ccTensorToHs_zero,
      norm_ccTensorToHs_zero]
    exact hc T
  | one =>
    rw [show ((1 : ℕ) : ℝ) = 1 by norm_num]
    exact norm_h1_metric_le q g s
  | more n hn _ =>
    obtain ⟨C, hC, hc⟩ := hn
    let A : TensorHs q 0 s ((n : ℝ) + 2) →L[ℝ] TensorHs q 0 s (n : ℝ) :=
      tensorHsInclusion (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith) -
        covariantRoughLaplacianHs q g s n
    refine ⟨C * ‖A‖, mul_nonneg hC (norm_nonneg _), fun T => ?_⟩
    let S := tensorCoreMetricEquiv q g 0 s T
    let U := tensorCoreMetricEquiv g q 0 s (oneMinusConnLapSmooth g 0 s S)
    have hA : A (ccTensorToHs q s ((n : ℝ) + 2) T) = ccTensorToHs q s (n : ℝ) U := by
      rw [sub_apply, tensorHsInclusion_ccTensorToHs, covariantRoughLaplacianHs_apply_ccTensorToHs]
      change ccToHsLin q s (n : ℝ) T - ccToHsLin q s (n : ℝ) _ = _
      rw [← map_sub]
      rfl
    have hU : tensorCoreMetricEquiv q g 0 s U = oneMinusConnLapSmooth g 0 s S :=
      SmoothCcTensor.ext rfl
    rw [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; rfl,
      ccTensorToHs_add_two_norm_eq_oneMinusConnLap]
    calc
      _ = ‖ccTensorToHs g s (n : ℝ) (tensorCoreMetricEquiv q g 0 s U)‖ := by rw [hU]
      _ ≤ C * ‖ccTensorToHs q s (n : ℝ) U‖ := hc U
      _ = C * ‖A (ccTensorToHs q s ((n : ℝ) + 2) T)‖ := by rw [hA]
      _ ≤ C * (‖A‖ * ‖ccTensorToHs q s ((n : ℝ) + 2) T‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm _) hC
      _ = _ := by ring

end RicciFlow.Analysis.Sobolev
