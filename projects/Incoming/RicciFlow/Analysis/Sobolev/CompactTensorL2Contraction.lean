/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.L2.Tensor.InnerSectionSmoothness
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.Operators
import Mathlib.MeasureTheory.Function.L2Space

/-! # Actual compact-coefficient contraction on native tensor L2 -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact coefficients yield a unique physical scalar L2 contraction with every valid bound. -/
def compactTensorL2ContractionContract (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (T : SmoothCcTensor g r s) : Prop :=
  (∃ B : ℝ, 0 ≤ B ∧ ∀ x, tensorPointwiseNorm g r s x (T.toFun x) ≤ B) ∧
    ∃! L : TensorL2 r s g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g),
      (∀ U : SmoothCcTensor g r s,
        L (U : TensorL2 r s g) =ᵐ[riemannianVolumeMeasure I M g]
          fun x => tensorInnerPointwise g r s x (T.toFun x) (U.toFun x)) ∧
      ∀ B : ℝ, 0 ≤ B →
        (∀ x, tensorPointwiseNorm g r s x (T.toFun x) ≤ B) → ‖L‖ ≤ B

omit [T2Space M] [SigmaCompactSpace M] in
private lemma coefficient_bound (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (T : SmoothCcTensor g r s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, tensorPointwiseNorm g r s x (T.toFun x) ≤ B := by
  have hc : Continuous (fun x => tensorPointwiseNorm g r s x (T.toFun x)) :=
    (Tensor.tensorInnerPointwise_contMDiff g r s T T).continuous.sqrt
  have hs : HasCompactSupport (fun x => tensorPointwiseNorm g r s x (T.toFun x)) :=
    T.hasCompactSupport_inner_self.comp_left Real.sqrt_zero
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hc
  refine ⟨max 0 B, le_max_left _ _, fun x => ?_⟩
  exact (le_abs_self _).trans ((hB x).trans (le_max_right _ _))

private lemma pairing_memLp (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (T U : SmoothCcTensor g r s) :
    MemLp (fun x => tensorInnerPointwise g r s x (T.toFun x) (U.toFun x)) 2
      (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  exact (Tensor.tensorInnerPointwise_contMDiff g r s T U).continuous.memLp_of_hasCompactSupport
    (T.hasCompactSupport_inner_cross U)

private def contractionCore (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (T : SmoothCcTensor g r s) :
    SmoothCcTensor g r s →ₗ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) where
  toFun U := (pairing_memLp g r s T U).toLp _
  map_add' U V := by
    apply Lp.ext
    filter_upwards [(pairing_memLp g r s T (U + V)).coeFn_toLp,
      Lp.coeFn_add ((pairing_memLp g r s T U).toLp _)
        ((pairing_memLp g r s T V).toLp _),
      (pairing_memLp g r s T U).coeFn_toLp,
      (pairing_memLp g r s T V).coeFn_toLp] with x hx ha hu hv
    rw [hx, ha, Pi.add_apply, hu, hv]
    simp only [SmoothCcTensor.toFun_add, Pi.add_apply, tensorInnerPointwise_add_right]
  map_smul' a U := by
    apply Lp.ext
    filter_upwards [(pairing_memLp g r s T (a • U)).coeFn_toLp,
      Lp.coeFn_smul a ((pairing_memLp g r s T U).toLp _),
      (pairing_memLp g r s T U).coeFn_toLp] with x hx ha hu
    rw [RingHom.id_apply, hx, ha, Pi.smul_apply, hu]
    simp only [SmoothCcTensor.toFun_smul, Pi.smul_apply,
      tensorInnerPointwise_smul_right, smul_eq_mul]

private lemma scalar_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma contractionCore_bound (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (T : SmoothCcTensor g r s) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, tensorPointwiseNorm g r s x (T.toFun x) ≤ B)
    (U : SmoothCcTensor g r s) : ‖contractionCore g r s T U‖ ≤ B * ‖U‖ := by
  have hp (x) : tensorInnerPointwise g r s x (T.toFun x) (U.toFun x) ^ 2 ≤
      B ^ 2 * tensorInnerPointwise g r s x (U.toFun x) (U.toFun x) := by
    have ht := (sq_le_sq₀ (Real.sqrt_nonneg _) hB).mpr (hb x)
    change Real.sqrt (tensorInnerPointwise g r s x (T.toFun x) (T.toFun x)) ^ 2 ≤ B ^ 2 at ht
    rw [Real.sq_sqrt (tensorInnerPointwise_nonneg g r s x _)] at ht
    exact (tensorInnerPointwise_sq_le_mul g r s x _ _).trans
      (mul_le_mul_of_nonneg_right ht (tensorInnerPointwise_nonneg g r s x _))
  have hi := integral_mono (pairing_memLp g r s T U).integrable_sq
    ((U.integrable_inner_cross U).const_mul (B ^ 2)) hp
  have hcore : ‖contractionCore g r s T U‖ ^ 2 =
      ∫ x, tensorInnerPointwise g r s x (T.toFun x) (U.toFun x) ^ 2
        ∂riemannianVolumeMeasure I M g := by
    rw [scalar_norm_sq]
    apply integral_congr_ae
    filter_upwards [(pairing_memLp g r s T U).coeFn_toLp] with x hx
    exact congrArg (fun a : ℝ => a ^ 2) hx
  have hu : ‖U‖ ^ 2 = ∫ x,
      tensorInnerPointwise g r s x (U.toFun x) (U.toFun x)
        ∂riemannianVolumeMeasure I M g := by
    rw [← real_inner_self_eq_norm_sq, SmoothCcTensor.inner_def]
    rfl
  rw [integral_const_mul, ← hu, ← hcore, ← mul_pow] at hi
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp hi

/-- Every compact smooth tensor coefficient induces its unique physical scalar L2 contraction. -/
theorem compact_tensor_l2_contraction (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (T : SmoothCcTensor g r s) : compactTensorL2ContractionContract g r s T := by
  obtain ⟨B, hB, hb⟩ := coefficient_bound g r s T
  let F := (contractionCore g r s T).mkContinuous B (contractionCore_bound g r s T B hB hb)
  let L := F.fromCompletion
  have hc (U : SmoothCcTensor g r s) : L (U : TensorL2 r s g) =ᵐ[
      riemannianVolumeMeasure I M g]
        fun x => tensorInnerPointwise g r s x (T.toFun x) (U.toFun x) := by
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    exact (pairing_memLp g r s T U).coeFn_toLp
  refine ⟨⟨B, hB, hb⟩, L, ⟨hc, ?_⟩, ?_⟩
  · intro C hC hcB
    apply L.opNorm_le_bound hC
    intro a
    refine UniformSpace.Completion.induction_on a
      (isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)) ?_
    intro U
    rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
    exact contractionCore_bound g r s T C hC hcB U
  · intro K hK
    apply ContinuousLinearMap.ext
    intro a
    refine UniformSpace.Completion.induction_on a (isClosed_eq K.continuous L.continuous) ?_
    intro U
    exact Lp.ext ((hK.1 U).trans (hc U).symm)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
