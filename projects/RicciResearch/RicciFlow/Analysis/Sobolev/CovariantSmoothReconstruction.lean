/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Spectral.Tensor.SmoothSection.SmoothTensorAllOrderCompleteness
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCoreL2
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothInclusion
import Mathlib.Analysis.SpecificLimits.Basic

/-! Smooth reconstruction from a compatible family of covariant Sobolev
fields of all integer orders, using simultaneous smooth approximation. -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff Topology BigOperators

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private theorem exists_intrinsic_bound (q : SmoothRiemannianMetric I M) (s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor q 0 s,
      ‖IntrinsicSobolev.SmoothCcTensor.toHs k S‖ ≤
        C * ‖ccTensorToHs q s ((2 * k : ℕ) : ℝ) S‖ := by
  obtain ⟨C1, hC1, h1⟩ := exists_toHs_norm_le_iteratedCovGrad_tensorL2Norm_sum q 0 s k
  obtain ⟨C2, hC2, h2⟩ := hsJet_le q s (2 * k)
  refine ⟨C1 * C2, mul_nonneg hC1 hC2, ?_⟩
  intro S
  have h := h1 S
  simp_rw [tensorL2Norm_toFun_eq_norm] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (h2 S) hC1).trans_eq (mul_assoc _ _ _).symm)

private theorem exists_simultaneous_approximation
    (q : SmoothRiemannianMetric I M) (s : ℕ)
    (u : ∀ n : ℕ, TensorHs q 0 s (n : ℝ))
    (hu : ∀ (n m : ℕ) (hnm : n ≤ m),
      tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ)) (u m) = u n) :
    ∃ F : ℕ → SmoothCcTensor q 0 s, ∀ k : ℕ,
      Tendsto (fun n => ccTensorToHs q s (k : ℝ) (F n)) atTop (𝓝 (u k)) := by
  classical
  have happrox (n : ℕ) : ∃ S : SmoothCcTensor q 0 s,
      dist (ccTensorToHs q s (n : ℝ) S) (u n) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨S, hS⟩ := Metric.denseRange_iff.mp
      (ccToHsLin_dense q s (by positivity : (0 : ℝ) ≤ (n : ℝ))) (u n)
      (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨S, by simpa only [ccToHsLin_apply, dist_comm] using hS⟩
  choose F hF using happrox
  refine ⟨F, ?_⟩
  intro k
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n => dist_nonneg)) _
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [eventually_ge_atTop k] with n hkn
  have hinc : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hbound := tensorHsInclusion_norm_le (g := q) (r := 0) (s := s) hinc
    (ccTensorToHs q s (n : ℝ) (F n) - u n)
  rw [map_sub, tensorHsInclusion_ccTensorToHs, hu k n hkn] at hbound
  rw [dist_eq_norm]
  exact hbound.trans (by simpa only [dist_eq_norm] using (hF n).le)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem intrinsic_toHs_sub (q : SmoothRiemannianMetric I M) (s k : ℕ)
    (A B : SmoothCcTensor q 0 s) :
    IntrinsicSobolev.SmoothCcTensor.toHs k (A - B) =
      IntrinsicSobolev.SmoothCcTensor.toHs k A - IntrinsicSobolev.SmoothCcTensor.toHs k B := by
  change ((⟨A - B⟩ : IntrinsicSobolev.SmoothCcTensorHs q 0 s k) :
      IntrinsicSobolev.TensorPouSobolevHilbert q 0 s k) =
    ((⟨A⟩ : IntrinsicSobolev.SmoothCcTensorHs q 0 s k) :
      IntrinsicSobolev.TensorPouSobolevHilbert q 0 s k) -
    ((⟨B⟩ : IntrinsicSobolev.SmoothCcTensorHs q 0 s k) :
      IntrinsicSobolev.TensorPouSobolevHilbert q 0 s k)
  rw [← UniformSpace.Completion.coe_sub]
  rfl

private theorem intrinsic_cauchy_of_spectral_tendsto
    (q : SmoothRiemannianMetric I M) (s k : ℕ) (F : ℕ → SmoothCcTensor q 0 s)
    (u : TensorHs q 0 s ((2 * k : ℕ) : ℝ))
    (hF : Tendsto (fun n => ccTensorToHs q s ((2 * k : ℕ) : ℝ) (F n)) atTop (𝓝 u)) :
    CauchySeq (fun n => IntrinsicSobolev.SmoothCcTensor.toHs k (F n)) := by
  obtain ⟨C, hC, hbound⟩ := exists_intrinsic_bound q s k
  have hc := hF.cauchySeq
  rw [Metric.cauchySeq_iff'] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε / (C + 1)) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn
  have h := hbound (F n - F N)
  rw [intrinsic_toHs_sub q s k] at h
  have hsub : ccTensorToHs q s ((2 * k : ℕ) : ℝ) (F n - F N) =
      ccTensorToHs q s ((2 * k : ℕ) : ℝ) (F n) -
        ccTensorToHs q s ((2 * k : ℕ) : ℝ) (F N) :=
    (ccToHsLin q s ((2 * k : ℕ) : ℝ)).map_sub _ _
  rw [hsub] at h
  have hn' := hN n hn
  rw [dist_eq_norm] at hn' ⊢
  have hC1 : 0 < C + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hn'.le hC
  have hlast : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hC1]
    nlinarith
  exact h.trans_lt (hmul.trans_lt hlast)

/-- The spectral Sobolev realization of smooth covariant tensors is
injective at every real order. -/
theorem ccTensorToHs_injective (q : SmoothRiemannianMetric I M) (s : ℕ) (σ : ℝ) :
    Function.Injective (ccTensorToHs q s σ) := by
  intro S T hST
  apply SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq
  have hc := tensorResolventL2_isCompactOperator q 0 s
  apply (tensorResolventHilbertEigenbasisSigma hc).repr.injective
  ext i
  change tensorL2Coeff hc (SmoothCcTensor.toL2 S) i = tensorL2Coeff hc (SmoothCcTensor.toL2 T) i
  have h := congrArg (fun U => U.coeff i) hST
  simpa only [ccTensorToHs_coeff] using h

/-- A compatible field in every nonnegative integer covariant Sobolev space
is represented by one smooth tensor, with equality in every Sobolev space. -/
theorem exists_smooth_of_compatible_covariant_sobolev
    (q : SmoothRiemannianMetric I M) (s : ℕ)
    (u : ∀ n : ℕ, TensorHs q 0 s (n : ℝ))
    (hu : ∀ (n m : ℕ) (hnm : n ≤ m),
      tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ)) (u m) = u n) :
    ∃ S : SmoothCcTensor q 0 s, ∀ n : ℕ, ccTensorToHs q s (n : ℝ) S = u n := by
  obtain ⟨F, hF⟩ := exists_simultaneous_approximation q s u hu
  have hc := tensorResolventL2_isCompactOperator q 0 s
  let J := tensorHsToL2 hc (by norm_num : (0 : ℝ) ≤ ((0 : ℕ) : ℝ))
  have hL2 : Tendsto (fun n => (F n : TensorL2 0 s q)) atTop (𝓝 (J (u 0))) := by
    have h := J.continuous.tendsto (u 0) |>.comp (hF 0)
    simpa only [Function.comp_def, J, tensorHsToL2_ccTensorToHs, SmoothCcTensor.toL2_apply] using h
  have hcauchy (k : ℕ) :
      CauchySeq (fun n => IntrinsicSobolev.SmoothCcTensor.toHs (2 * k) (F n)) :=
    intrinsic_cauchy_of_spectral_tendsto q s (2 * k) F (u (2 * (2 * k))) (hF (2 * (2 * k)))
  obtain ⟨S, hS⟩ := smoothCcTensor_limit_of_allOrders_toHs_cauchy q 0 s (J (u 0)) F hcauchy hL2
  refine ⟨S, ?_⟩
  intro n
  apply TensorHs.ext
  funext i
  rw [ccTensorToHs_coeff, SmoothCcTensor.toL2_apply]
  change tensorL2Coeff hc (S : TensorL2 0 s q) i = (u n).coeff i
  rw [hS]
  change tensorL2Coeff hc (tensorHsToL2 hc _ (u 0)) i = _
  rw [tensorHsToL2_tensorL2Coeff]
  have h := congrArg (fun v => v.coeff i) (hu 0 n (Nat.zero_le n))
  rw [tensorHsInclusion_coeff_apply] at h
  exact h.symm

end RicciFlow.Analysis.Sobolev
