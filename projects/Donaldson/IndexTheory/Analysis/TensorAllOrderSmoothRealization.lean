import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCoreL2
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothInclusion
import DifferentialGeometry.Analysis.Spectral.Tensor.SmoothSection.SmoothTensorAllOrderCompleteness
import DifferentialGeometry.Analysis.Sobolev.Embedding.Reverse.HebeyToHilbertSobolev

/-! # All-order spectral regularity realizes the original tensor

A single diagonal sequence of smooth tensors converges to the prescribed L²
vector and is Cauchy in every physical Sobolev norm. The existing all-order
chart completeness theorem therefore produces one smooth representative.
-/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (s : ℕ)

private theorem physical_sobolev_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : SmoothCcTensor g 0 s,
      ‖SmoothCcTensor.toHs (g := g) k T‖ ≤
        C * ‖ccTensorToHs g s ((2 * k : ℕ) : ℝ) T‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_toHs_norm_le_iteratedCovGrad_tensorL2Norm_sum g 0 s k
  obtain ⟨C₂, hC₂, h₂⟩ := hsJet_le g s (2 * k)
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun T => ?_⟩
  have hT : ‖SmoothCcTensor.toHs (g := g) k T‖ ≤
      C₁ * ∑ j ∈ Finset.range (2 * k + 1), ‖iteratedCovGrad g 0 s j T‖ := h₁ T
  exact hT.trans ((mul_le_mul_of_nonneg_left (h₂ T) hC₁).trans_eq (by ring))

private theorem physical_cauchy_of_spectral (F : ℕ → SmoothCcTensor g 0 s) (k : ℕ)
    (hF : CauchySeq (fun n => ccTensorToHs g s ((2 * k : ℕ) : ℝ) (F n))) :
    CauchySeq (fun n => SmoothCcTensor.toHs (g := g) k (F n)) := by
  obtain ⟨C, hC, hbound⟩ := physical_sobolev_bound g s k
  rw [Metric.cauchySeq_iff] at hF ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hF (ε / (C + 1)) (div_pos hε (by linarith))
  refine ⟨N, fun m hm n hn => ?_⟩
  have h := hbound (F m - F n)
  rw [DifferentialGeometry.Analysis.Sobolev.SmoothCcTensor.toHs_sub] at h
  have hs : ccTensorToHs g s ((2 * k : ℕ) : ℝ) (F m - F n) =
      ccTensorToHs g s ((2 * k : ℕ) : ℝ) (F m) -
        ccTensorToHs g s ((2 * k : ℕ) : ℝ) (F n) := map_sub (ccToHsLin g s _) _ _
  rw [hs, ← dist_eq_norm, ← dist_eq_norm] at h
  calc
    _ ≤ C * dist (ccTensorToHs g s ((2 * k : ℕ) : ℝ) (F m))
        (ccTensorToHs g s ((2 * k : ℕ) : ℝ) (F n)) := h
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (hN m hm n hn).le hC
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < C + 1)]; nlinarith

/-- In every covariant rank, all spectral Sobolev orders yield one smooth
representative of the original L² tensor, with no finite-support hypothesis. -/
theorem exists_smooth_tensor_of_forall_sobolev (u : TensorL2 0 s g)
    (hu : ∀ n : ℕ, ∃ v : TensorHs g 0 s (n : ℝ),
      tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 s) (by positivity) v = u) :
    ∃ T : SmoothCcTensor g 0 s, (T : TensorL2 0 s g) = u := by
  classical
  choose v hv using hu
  have happrox : ∀ n : ℕ, ∃ T : SmoothCcTensor g 0 s,
      dist (ccTensorToHs g s (n : ℝ) T) (v n) < (1 : ℝ) / (n + 1) := by
    intro n
    simpa only [ccToHsLin_apply, dist_comm] using
      (ccToHsLin_dense g s (by positivity : (0 : ℝ) ≤ n)).exists_dist_lt
        (v n) (ε := (1 : ℝ) / (n + 1)) (by positivity)
  choose F hF using happrox
  have hcompat {k n : ℕ} (hkn : k ≤ n) :
      tensorHsInclusion (by exact_mod_cast hkn : (k : ℝ) ≤ n) (v n) = v k := by
    apply TensorHs.ext
    funext i
    have hn := tensorHsToL2_tensorL2Coeff
      (h_compact := tensorResolventL2_isCompactOperator g 0 s) (by positivity : (0 : ℝ) ≤ n) (v n) i
    have hk := tensorHsToL2_tensorL2Coeff
      (h_compact := tensorResolventL2_isCompactOperator g 0 s) (by positivity : (0 : ℝ) ≤ k) (v k) i
    rw [hv n] at hn
    rw [hv k] at hk
    exact hn.symm.trans hk
  have htendsto (k : ℕ) :
      Tendsto (fun n => ccTensorToHs g s (k : ℝ) (F n)) atTop (𝓝 (v k)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall (fun n => dist_nonneg))
      (show ∀ᶠ n : ℕ in atTop,
        dist (ccTensorToHs g s (k : ℝ) (F n)) (v k) ≤ (1 : ℝ) / (n + 1) from ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop k] with n hn
    let J := tensorHsInclusion (g := g) (r := 0) (s := s)
      (by exact_mod_cast hn : (k : ℝ) ≤ n)
    have hJF : J (ccTensorToHs g s (n : ℝ) (F n)) = ccTensorToHs g s (k : ℝ) (F n) :=
      tensorHsInclusion_ccTensorToHs g s (by exact_mod_cast hn) (F n)
    rw [← hJF, ← hcompat hn, dist_eq_norm, ← map_sub]
    exact (tensorHsInclusion_norm_le _ _).trans (by simpa only [dist_eq_norm] using (hF n).le)
  apply smoothCcTensor_limit_of_allOrders_toHs_cauchy g 0 s u F
  · intro k
    exact physical_cauchy_of_spectral g s F (2 * k) (htendsto (2 * (2 * k))).cauchySeq
  · have h := (tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 s)
        (by positivity : (0 : ℝ) ≤ (0 : ℕ))).continuous.tendsto (v 0) |>.comp (htendsto 0)
    simpa only [Function.comp_def, tensorHsToL2_ccTensorToHs, SmoothCcTensor.toL2_apply,
      hv 0] using h

end IndexTheory.Analysis
