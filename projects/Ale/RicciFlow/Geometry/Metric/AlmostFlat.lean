/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CompactDiameter
import RicciFlow.Geometry.Metric.DescentBounds
import DifferentialGeometry.Geometry.Metric.DistancePullback

/-! # The metric contract for almost flatness

The dimensionless bound uses actual sectional curvature and the actual
Riemannian path diameter. A nonnegative curvature bound is supplied explicitly;
no supremum over an empty space of two-planes is needed in dimensions zero or
one. Finiteness is required before the extended diameter is converted to a real.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An explicit dimensionless almost-flat bound for the supplied metric. -/
def SmoothRiemannianMetric.AlmostFlatBound (g : SmoothRiemannianMetric I M) (ε : ℝ) : Prop :=
  riemannianEDiamOf g Set.univ ≠ ⊤ ∧ ∃ K : ℝ, 0 ≤ K ∧
    (∀ x v w, LinearIndependent ℝ ![v, w] → |sectionalCurvature g x v w| ≤ K) ∧
    K * (riemannianDiamOf g Set.univ) ^ 2 < ε

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space M] [T2Space N]

/-- Pullback preserves the actual extended diameter, for arbitrary subsets. -/
theorem riemannianEDiamOf_pullbackMetricCross (g : SmoothRiemannianMetric J N)
    (Φ : M ≃ₘ⟮I, J⟯ N) (s : Set M) :
    riemannianEDiamOf (Diffeomorph.pullbackMetricCross g Φ) s =
      riemannianEDiamOf g (Φ '' s) := by
  apply le_antisymm
  · apply (riemannianEDiamOf_le_iff _ _ _).mpr
    intro x hx y hy
    rw [Geometry.Metric.edistOf_pullbackMetricCross]
    exact (riemannianEDiamOf_le_iff g (Φ '' s) _).mp le_rfl _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  · apply (riemannianEDiamOf_le_iff _ _ _).mpr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← Geometry.Metric.edistOf_pullbackMetricCross g Φ]
    exact (riemannianEDiamOf_le_iff _ s _).mp le_rfl x hx y hy

/-- The same exact equality for the real diameter. -/
theorem riemannianDiamOf_pullbackMetricCross (g : SmoothRiemannianMetric J N)
    (Φ : M ≃ₘ⟮I, J⟯ N) (s : Set M) :
    riemannianDiamOf (Diffeomorph.pullbackMetricCross g Φ) s =
      riemannianDiamOf g (Φ '' s) :=
  congrArg ENNReal.toReal (riemannianEDiamOf_pullbackMetricCross g Φ s)

variable [I.Boundaryless] [J.Boundaryless]

/-- Almost flatness is preserved by an actual smooth diffeomorphism and its
constructed pullback metric, even when source and target use different models. -/
theorem SmoothRiemannianMetric.AlmostFlatBound.pullback
    {g : SmoothRiemannianMetric J N} {ε : ℝ} (h : g.AlmostFlatBound ε)
    (Φ : M ≃ₘ⟮I, J⟯ N) : (Diffeomorph.pullbackMetricCross g Φ).AlmostFlatBound ε := by
  obtain ⟨hfinite, K, hK, hsec, hsmall⟩ := h
  have himage : Φ '' Set.univ = Set.univ := Set.image_univ_of_surjective Φ.surjective
  refine ⟨?_, K, hK, ?_, ?_⟩
  · rwa [riemannianEDiamOf_pullbackMetricCross, himage]
  · have heq : localPullMetric g Φ Φ.isLocalDiffeomorph =
        Diffeomorph.pullbackMetricCross g Φ := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      rw [localPullMetric_inner, Diffeomorph.pullbackMetricCross_inner]
    rw [← heq]
    exact abs_sectionalCurvature_localPullMetric_le g Φ Φ.isLocalDiffeomorph hsec
  · rwa [riemannianDiamOf_pullbackMetricCross, himage]

end DifferentialGeometry
