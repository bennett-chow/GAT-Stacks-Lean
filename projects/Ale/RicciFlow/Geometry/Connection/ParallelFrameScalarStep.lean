/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ParallelFrame
import RicciFlow.Geometry.Connection.ScalarTorsionMeanStep

/-! # Scalar correctors produce the actual parallelism gauge step

The same geometric gauge from the scalar correction theorem is retained. Its
metric-relative size and all three genuine torsion estimates refer to the
canonical simultaneous metric/connection/frame change, ready for iteration.
-/

noncomputable section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.SmoothOrthonormalParallelism
open Geometry.Hodge.Frame
open DifferentialForm (normalizedMetric toFormL2)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual scalar pointwise bounds give a bounded geometric step, including
its actual pre-projection residual against the transported old mean. -/
theorem exists_gauge_step_of_scalar_corrector (P : SmoothOrthonormalParallelism I M ι)
    (α : ι → DifferentialForm I M 1)
    {t u Kσ Kρ : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hKσ : 0 ≤ Kσ) (hKρ : 0 ≤ Kρ)
    (hsmall : Kσ * u ≤ 1 / 2) (hut : u ≤ 2 * t)
    (hTbound : ∀ x, orderedTorsionNorm P.metric P.connection P.frame x ≤ t)
    (hQbound : ∀ x, orderedBilinearNorm (P.metric.inner x) (fun i => P.frame i x)
      (P.connection.torsion x - frameTensorMeanProjection P.metric P.frame P.isFrame
        P.orthonormal (frameTorsionForm P.metric P.frame) x) ≤ u)
    (hαbound : ∀ x, Real.sqrt (∑ a,
      (normalizedMetric P.metric 1).inner x (α a x) (α a x)) ≤ Kσ * u)
    (hρbound : ∀ x,
      let ρ := fun a =>
        frameMeanComplement P.metric P.frame P.isFrame P.orthonormal 2
          (DifferentialForm.exteriorDerivative
            (coefficientRepresenter P.metric P.frame 1 (fun _ => a) + α a)) +
        frameMeanProjection P.metric P.frame P.isFrame P.orthonormal 2
          (toFormL2 P.metric 2 (DifferentialForm.exteriorDerivative (α a)))
      Real.sqrt (2 * ∑ a, (normalizedMetric P.metric 2).inner x (ρ a x) (ρ a x)) ≤ Kρ * t * u) :
    ∃ φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x,
    ∃ hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))),
      (∀ x, (φ x).toContinuousLinearMap =
        ContinuousLinearMap.id ℝ _ + frameEndomorphism P.frame α x) ∧
      (∀ x v, Real.sqrt (P.metric.inner x (φ x v - v) (φ x v - v)) ≤
        (Kσ * u) * Real.sqrt (P.metric.inner x v v)) ∧
      let P' := P.gauge φ hφ
      ∀ x, orderedTorsionNorm P'.metric P'.connection P'.frame x ≤
          (1 + 24 * (Kσ + Kρ) * u) * t ∧
        orderedBilinearNorm (P'.metric.inner x) (fun i => P'.frame i x)
          (P'.connection.torsion x - frameTensorMeanProjection P'.metric P'.frame
            P'.isFrame P'.orthonormal (frameTorsionForm P'.metric P'.frame) x) ≤
          48 * (Kσ + Kρ) * t * u ∧
        orderedBilinearNorm (P'.metric.inner x) (fun i => P'.frame i x)
          (P'.connection.torsion x -
            (frameTensorMeanProjection P.metric P.frame P.isFrame P.orthonormal
              (frameTorsionForm P.metric P.frame)).gaugeBilinear φ hφ x) ≤
          24 * (Kσ + Kρ) * t * u := by
  obtain ⟨φ, hφ, hφσ, Y, hYframe, hYorth, hY, hYD, hfinal⟩ :=
    exists_gauge_torsionMean_step_of_scalar_corrector
      P.metric P.connection P.frame P.isFrame P.orthonormal P.parallel α
      ht hu hKσ hKρ hsmall hut hTbound hQbound hαbound hρbound
  have hYeq : Y = (P.gauge φ hφ).frame := by
    funext i
    apply ContMDiffSection.ext
    intro x
    exact (hY i x).trans (gauge_frame P φ hφ i x).symm
  subst Y
  refine ⟨φ, hφ, hφσ, ?_, ?_⟩
  · intro x v
    have he : φ x v - v = frameEndomorphism P.frame α x v := by
      have hh := congrArg (fun f : TangentSpace I x →L[ℝ] TangentSpace I x => f v) (hφσ x)
      change φ x v = v + frameEndomorphism P.frame α x v at hh
      rw [hh]
      abel
    rw [he]
    exact (frameEndomorphism_metric_norm_le P.metric P.frame P.orthonormal α x v).trans
      (mul_le_mul_of_nonneg_right (hαbound x) (Real.sqrt_nonneg _))
  · dsimp only
    intro x
    constructor
    · exact (hfinal x).1
    constructor
    · simpa only [gauge_metric, gauge_connection] using (hfinal x).2.1
    · simpa only [gauge_metric, gauge_connection] using (hfinal x).2.2

end DifferentialGeometry.SmoothOrthonormalParallelism
