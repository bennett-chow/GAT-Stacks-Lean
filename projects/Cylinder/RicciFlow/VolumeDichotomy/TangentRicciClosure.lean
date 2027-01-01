/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SmoothTangentReferenceVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedRicciConvergence
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-! Nonnegative Ricci curvature passes to actual pointed smooth limits,
including the true scalar rescalings of the original good smooth slices.
The pinned two-jet Ricci convergence theorem supplies the convergence; no
Ricci convergence or target sign is assumed separately. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology ENNReal
universe u uE uH
namespace RicciFlow.VolumeDichotomy
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

omit [NeZero (Module.finrank ℝ E)] in
/-- Ordinary pointed C² Ricci closure on the actual varying source manifolds. -/
theorem pointed_smooth_limit_ricci_nonneg
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {φ : ℕ → ℕ} (Φ : PointedRiemannianConvergenceMaps X P φ)
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Φ i)
    (hRic : ∀ i y, ∀ v : TangentSpace I y, 0 ≤ ricciTensor (X.obj i).metric y v v) :
    ∀ y, ∀ v : TangentSpace I y, 0 ≤ ricciTensor P.metric y v v := by
  intro y v
  apply ge_of_tendsto (pointedRicci_tendsto_of_metricCG_canonical_domains C hcanonical y v)
  exact Eventually.of_forall (fun i => hRic (φ i) (Φ.map i y) _)

omit [NeZero (Module.finrank ℝ E)] in
/-- Genuine metric rescaling preserves the covariant Ricci form, so its
nonnegativity passes from the original good slices to their smooth tangent.
Only the original curvature sign is an input. -/
theorem length_rescaled_pointed_limit_ricci_nonneg
    (X : PointedRiemannianSeq.{u, uE, uH} I) (ℓ : ℕ → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    {P : PointedRiemannianManifold.{u, uE, uH} I} {φ : ℕ → ℕ}
    (Φ : PointedRiemannianConvergenceMaps (lengthRescaledPointedSequence X ℓ hℓ) P φ)
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Φ i)
    (hRic : ∀ i y, ∀ v : TangentSpace I y, 0 ≤ ricciTensor (X.obj i).metric y v v) :
    ∀ y, ∀ v : TangentSpace I y, 0 ≤ ricciTensor P.metric y v v := by
  apply pointed_smooth_limit_ricci_nonneg Φ C hcanonical
  intro i
  change ∀ y, ∀ v : TangentSpace I y, 0 ≤ ricciTensor
    (scaleMetric (((ℓ i)⁻¹)^2) (sq_pos_of_pos (inv_pos.mpr (hℓ i)))
      (X.obj i).metric) y v v
  intro y v
  rw [ricciTensor_scaleMetric]
  exact hRic i y v

end RicciFlow.VolumeDichotomy
