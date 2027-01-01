/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlinePartialMap
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! # Genuine pullback metric values for the full-slice partial flow map -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry TopologicalSpace
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- The actual target metric evaluated on the actual full-slice partial map
is exactly the actual pullback metric on the open carrier. -/
theorem worldline_partialDiffeomorph_inner_eq_open_pullback
    (U : Opens M) (φ : U → N) (hφ : IsLocalDiffeomorph I J ∞ φ)
    (Φ : PartialDiffeomorph I J M N ∞) (hsource : (U : Set M) ⊆ Φ.source)
    (heq : ∀ x : U, Φ x = φ x) (g : SmoothRiemannianMetric J N)
    (x : U) (v w : TangentSpace I x) :
    g.inner (Φ x) (mfderiv I J (Φ : M → N) (x : M) v)
      (mfderiv I J (Φ : M → N) (x : M) w) =
      (localPullMetric g φ hφ).inner x v w := by
  have hd := worldline_partialDiffeomorph_mfderiv_open_carrier U φ Φ hsource heq x
  rw [localPullMetric_inner, hd, heq x]
  rfl


/-- A genuine comparison on an open flow carrier is a comparison for the
actual ambient partial-map differential, precisely as required by first exit. -/
theorem worldline_partialDiffeomorph_metric_comparison
    (U : Opens M) (φ : U → N) (hφ : IsLocalDiffeomorph I J ∞ φ)
    (Φ : PartialDiffeomorph I J M N ∞) (hsource : (U : Set M) ⊆ Φ.source)
    (heq : ∀ x : U, Φ x = φ x) (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (k : SmoothRiemannianMetric I U)
    (hk : k = localPullMetric h φ hφ) {K : Set M} (hK : K ⊆ U) {c C : ℝ}
    (hcomp : ∀ x : U, (x : M) ∈ K → ∀ v : TangentSpace I x,
      c * g.inner x v v ≤ k.inner x v v ∧ k.inner x v v ≤ C * g.inner x v v) :
    ∀ z ∈ K, ∀ v : TangentSpace I z,
      c * g.inner z v v ≤ h.inner (Φ z) (mfderiv I J (Φ : M → N) z v)
        (mfderiv I J (Φ : M → N) z v) ∧
      h.inner (Φ z) (mfderiv I J (Φ : M → N) z v)
        (mfderiv I J (Φ : M → N) z v) ≤ C * g.inner z v v := by
  intro z hz v
  let x : U := ⟨z, hK hz⟩
  have hi := worldline_partialDiffeomorph_inner_eq_open_pullback U φ hφ Φ hsource heq h x v v
  have hh := hcomp x hz v
  rw [hk] at hh
  rw [hi]
  exact hh

end RicciFlow.VolumeDichotomy
