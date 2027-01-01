/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ParallelFrameGaugeSymmetry
import RicciFlow.Geometry.Metric.ScalarVarianceComparison
import RicciFlow.Geometry.Hodge.ScalarVariance

/-! # Actual geometric symmetry through stationary scalar gauge iteration

The original scalar variance estimate and the constructed metric comparison
supply variational uniqueness at every step. The same stationary corrections
then preserve each original isometry and its constant frame action. No separate
symmetry assumption on the correction or on a later iterate is required.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry
open Integral.Measure Geometry.Operator Geometry.Hodge.Frame
open DifferentialForm (l2Pairing exteriorDerivative zeroFormLinearEquiv)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same actual stationary scalar corrections preserve every original
isometry with constant frame action throughout the actual gauge sequence.
The scalar variance input is required only for the initial metric. -/
theorem gauge_sequence_symmetry_of_stationary_correctors [NeZero (Module.finrank ℝ E)]
    (P : ℕ → SmoothOrthonormalParallelism I M ι)
    (φ : ℕ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ n x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (hnext : ∀ n, P (n + 1) = (P n).gauge (φ n) (hφ n))
    {Q C₀ t : ℝ} (hQ : 0 < Q) (hC₀ : 0 ≤ C₀) (ht : 0 ≤ t)
    (hcmp : ∀ n x v, (P 0).metric.inner x v v ≤ Q * (P n).metric.inner x v v ∧
      (P n).metric.inner x v v ≤ Q * (P 0).metric.inner x v v)
    (hgap : ∀ f : C^∞⟮I, M; ℝ⟯,
      let μ := riemannianVolumeMeasure I M (P 0).metric
      (∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ) ≤
        C₀ * ∫ x, normGradSqFun (P 0).metric f x ∂μ)
    (hT : ∀ n x, orderedTorsionNorm (P n).metric (P n).connection (P n).frame x ≤ t)
    (hsmall : 9 * (3 * (Fintype.card ι : ℝ)^4 + (Fintype.card ι : ℝ)^6) * t^2 *
      (C₀ * Q ^ (Module.finrank ℝ E + 1)) ≤ 1 / 2)
    (hprojection : 36 * (5 * (Fintype.card ι : ℝ)^5 + (Fintype.card ι : ℝ)^6) * t^2 *
      (8 * ((C₀ * Q ^ (Module.finrank ℝ E + 1)) + 1)) ≤ 1 / 2)
    (hcorrect : ∀ n, ∃ α : ι → smoothMeanZeroFrameForms (P n).metric (P n).frame
        (P n).isFrame (P n).orthonormal 1,
      (∀ i (β : smoothMeanZeroFrameForms (P n).metric (P n).frame
          (P n).isFrame (P n).orthonormal 1),
        frameProjectedPairing (P n).metric (P n).frame (P n).isFrame (P n).orthonormal 0
          (coefficientRepresenter (P n).metric (P n).frame 1 (fun _ => i) + (α i).val)
            β.val = 0) ∧
      ∀ x, (φ n x).toContinuousLinearMap = ContinuousLinearMap.id ℝ _ +
        frameEndomorphism (P n).frame (fun i => (α i).val) x)
    (Φ : M ≃ₘ⟮I, I⟯ M) (A : ι → ι → ℝ)
    (hmetric : ∀ x v w, (P 0).metric.inner (Φ x)
      (mfderiv I I Φ x v) (mfderiv I I Φ x w) = (P 0).metric.inner x v w)
    (hAX : ∀ i x, mfderiv I I Φ x ((P 0).frame i x) = ∑ j, A i j • (P 0).frame j (Φ x)) :
    ∀ n,
      (∀ x v w, (P n).metric.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) =
        (P n).metric.inner x v w) ∧
      (∀ i x, mfderiv I I Φ x ((P n).frame i x) = ∑ j, A i j • (P n).frame j (Φ x)) ∧
      ∀ x v, mfderiv I I Φ x (φ n x v) = φ n (Φ x) (mfderiv I I Φ x v) := by
  let C := C₀ * Q ^ (Module.finrank ℝ E + 1)
  have hC : 0 ≤ C := mul_nonneg hC₀ (pow_nonneg hQ.le _)
  have hvariance (n : ℕ) (f : C^∞⟮I, M; ℝ⟯) :
      integralSmooth (P n).metric (f ^ 2) ≤
        C * l2Pairing (P n).metric 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
          (exteriorDerivative (zeroFormLinearEquiv.symm f)) +
        ((riemannianVolumeMeasure I M (P n).metric).real Set.univ)⁻¹ *
          (integralSmooth (P n).metric f) ^ 2 := by
    apply integralSmooth_sq_le_of_scalar_variance
    exact Geometry.integral_norm_sub_average_sq_le_of_metric_comparison
      (P 0).metric (P n).metric hQ hC₀ (fun x v => (hcmp n x v).1)
      (fun x v => (hcmp n x v).2) f.contMDiff (hgap f)
  have hstep (n : ℕ)
      (hm : ∀ x v w, (P n).metric.inner (Φ x)
        (mfderiv I I Φ x v) (mfderiv I I Φ x w) = (P n).metric.inner x v w)
      (ha : ∀ i x, mfderiv I I Φ x ((P n).frame i x) = ∑ j, A i j • (P n).frame j (Φ x)) :
      (∀ x v, mfderiv I I Φ x (φ n x v) = φ n (Φ x) (mfderiv I I Φ x v)) ∧
      (∀ x v w, (P (n + 1)).metric.inner (Φ x)
        (mfderiv I I Φ x v) (mfderiv I I Φ x w) = (P (n + 1)).metric.inner x v w) ∧
      ∀ i x, mfderiv I I Φ x ((P (n + 1)).frame i x) =
        ∑ j, A i j • (P (n + 1)).frame j (Φ x) := by
    obtain ⟨α, hα, hφσ⟩ := hcorrect n
    rw [hnext n]
    exact (P n).gauge_symmetry_of_stationary_coframeCorrection Φ hm A ha ht (hT n)
      C ((riemannianVolumeMeasure I M (P n).metric).real Set.univ)⁻¹
      hC (hvariance n) hsmall hprojection α hα (φ n) (hφ n) hφσ
  have hsym (n : ℕ) :
      (∀ x v w, (P n).metric.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) =
        (P n).metric.inner x v w) ∧
      ∀ i x, mfderiv I I Φ x ((P n).frame i x) = ∑ j, A i j • (P n).frame j (Φ x) := by
    induction n with
    | zero => exact ⟨hmetric, hAX⟩
    | succ n ih => exact (hstep n ih.1 ih.2).2
  exact fun n => ⟨(hsym n).1, (hsym n).2, (hstep n (hsym n).1 (hsym n).2).1⟩

end DifferentialGeometry
