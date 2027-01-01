/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ParallelFrame
import RicciFlow.Geometry.Connection.GaugeSymmetry
import RicciFlow.Geometry.Hodge.FrameCorrectionEquivariance

/-! # Actual variational coframe correction preserves geometric symmetries

The correction is the same smooth mean-zero stationary family used in the
geometric step. Variational uniqueness derives its commutation with each
original metric isometry. The actual gauged parallelism consequently retains
the same isometry and the same constant derivative action on its frame.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.SmoothOrthonormalParallelism
open Geometry.Hodge.Frame
open DifferentialForm (l2Pairing exteriorDerivative zeroFormLinearEquiv)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual stationarity and the proved uniqueness bounds preserve the original
symmetry through the same constructed geometric gauge, including its frame action. -/
theorem gauge_symmetry_of_stationary_coframeCorrection [NeZero (Module.finrank ℝ E)]
    (P : SmoothOrthonormalParallelism I M ι)
    (Φ : M ≃ₘ⟮I, I⟯ M)
    (hmetric : ∀ x v w,
      P.metric.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) =
        P.metric.inner x v w)
    (A : ι → ι → ℝ)
    (hAX : ∀ i x, mfderiv I I Φ x (P.frame i x) = ∑ j, A i j • P.frame j (Φ x))
    {t : ℝ} (ht : 0 ≤ t) (hT : ∀ x, orderedTorsionNorm P.metric P.connection P.frame x ≤ t)
    (C b : ℝ) (hC : 0 ≤ C)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth P.metric (f ^ 2) ≤
      C * l2Pairing P.metric 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth P.metric f) ^ 2)
    (hsmall : 9 * (3 * (Fintype.card ι : ℝ)^4 + (Fintype.card ι : ℝ)^6) * t^2 * C ≤ 1 / 2)
    (hprojection : 36 * (5 * (Fintype.card ι : ℝ)^5 + (Fintype.card ι : ℝ)^6) *
      t^2 * (8 * (C + 1)) ≤ 1 / 2)
    (α : ι → smoothMeanZeroFrameForms P.metric P.frame P.isFrame P.orthonormal 1)
    (hα : ∀ i (β : smoothMeanZeroFrameForms P.metric P.frame P.isFrame P.orthonormal 1),
      frameProjectedPairing P.metric P.frame P.isFrame P.orthonormal 0
        (coefficientRepresenter P.metric P.frame 1 (fun _ => i) + (α i).val) β.val = 0)
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (hφσ : ∀ x, (φ x).toContinuousLinearMap = ContinuousLinearMap.id ℝ _ +
      frameEndomorphism P.frame (fun i => (α i).val) x) :
    (∀ x v, mfderiv I I Φ x (φ x v) = φ (Φ x) (mfderiv I I Φ x v)) ∧
    (∀ x v w, (P.gauge φ hφ).metric.inner (Φ x)
        (mfderiv I I Φ x v) (mfderiv I I Φ x w) = (P.gauge φ hφ).metric.inner x v w) ∧
    ∀ i x, mfderiv I I Φ x ((P.gauge φ hφ).frame i x) =
      ∑ j, A i j • (P.gauge φ hφ).frame j (Φ x) := by
  have hc := mfderiv_gauge_eq_of_add_correction Φ φ
    (frameEndomorphism P.frame (fun i => (α i).val)) hφσ
    (mfderiv_coframeCorrection_eq P.metric P.frame P.isFrame P.orthonormal Φ hmetric
      A hAX P.connection P.parallel ht hT C b hC hP hsmall hprojection α hα)
  refine ⟨hc, ?_, ?_⟩
  · exact P.metric.gaugeMetric_isometry φ hφ Φ hmetric hc
  · exact mfderiv_inverse_gauge_frame (fun i x => P.frame i x)
      (fun i x => (P.gauge φ hφ).frame i x) Φ φ (gauge_frame P φ hφ) hc A hAX

end DifferentialGeometry.SmoothOrthonormalParallelism
