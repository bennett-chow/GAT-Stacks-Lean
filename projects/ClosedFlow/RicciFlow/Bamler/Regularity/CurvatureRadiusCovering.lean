/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureRadius
import DifferentialGeometry.Geometry.Metric.Covering.BallImage
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LocalPullbackCurvature

/-! # The actual two-sided curvature radius under Riemannian coverings

Open reference-time balls map onto the whole base balls, and the Riemann
norm at every time is the pullback norm. Admissible radii and their extended
suprema therefore agree, with the full original time carrier retained.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Regularity

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {D : RealTimeInterval}

/-- Every actual two-sided admissible radius agrees at a lifted pole of a
Riemannian covering. No compactness or curvature-bound premise is needed. -/
theorem isCurvatureRadius_localPullback_iff
    (S : SolutionOn (I := I) (M := N) D) (p : M → N)
    (hp : IsLocalDiffeomorph I I ∞ p) (hcover : IsCoveringMap p)
    (x : M) (t r : ℝ) :
    IsCurvatureRadius (S.localPullback p hp) x t r ↔ IsCurvatureRadius S (p x) t r := by
  have hnorm (s : ℝ) (y : M) :
      Real.sqrt (Tensor0SBundle.normSq0S ((S.localPullback p hp).base.metric s) y 4
        ((S.localPullback p hp).base.rm04 s y)) =
      Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric s) (p y) 4
        (S.base.rm04 s (p y))) := by
    simp only [SolutionFamily.rm04, metricRm04_apply, SolutionOn.localPullback_metric]
    rw [normSq0S_metricRm04At_localPullMetric]
  have hball : p '' riemannianBallOf ((S.localPullback p hp).base.metric t) x r =
      riemannianBallOf (S.base.metric t) (p x) r :=
    image_riemannianBallOf_of_coveringMap_localPullMetric
      ((S.localPullback p hp).base.metric t) (S.base.metric t) hp hcover rfl x r
  constructor
  · rintro ⟨hr, hbound⟩
    refine ⟨hr, ?_⟩
    intro s hs htime y hy
    have hy' : y ∈ p '' riemannianBallOf ((S.localPullback p hp).base.metric t) x r := by
      rwa [hball]
    obtain ⟨z, hz, rfl⟩ := hy'
    have h := hbound s hs htime z hz
    simpa only [hnorm] using h
  · rintro ⟨hr, hbound⟩
    refine ⟨hr, ?_⟩
    intro s hs htime y hy
    have hy' : p y ∈ riemannianBallOf (S.base.metric t) (p x) r := by
      rw [← hball]
      exact ⟨y, hy, rfl⟩
    simpa only [hnorm] using hbound s hs htime (p y) hy'

/-- The full original curvature radius is unchanged by a Riemannian covering,
including its infinite value and all actual source time endpoints. -/
theorem curvatureRadius_localPullback
    (S : SolutionOn (I := I) (M := N) D) (p : M → N)
    (hp : IsLocalDiffeomorph I I ∞ p) (hcover : IsCoveringMap p) (x : M) (t : ℝ) :
    curvatureRadius (S.localPullback p hp) x t = curvatureRadius S (p x) t := by
  change (⨆ r : ℝ, ⨆ _ : IsCurvatureRadius (S.localPullback p hp) x t r,
      ENNReal.ofReal r) =
    ⨆ r : ℝ, ⨆ _ : IsCurvatureRadius S (p x) t r, ENNReal.ofReal r
  simp_rw [isCurvatureRadius_localPullback_iff S p hp hcover]

/-- Combining a genuine covering with the canonical parabolic rescaling gives
the exact radius transport law used in orientation/scale normalization. -/
theorem curvatureRadius_covering_parabolicSolution
    (S : SolutionOn (I := I) (M := N) D) (p : M → N)
    (hp : IsLocalDiffeomorph I I ∞ p) (hcover : IsCoveringMap p)
    (τ c : ℝ) (hc : 0 < c) (hτ : τ ∈ D.carrier) (x : M) (t : ℝ) :
    curvatureRadius (parabolicSolution (S.localPullback p hp) τ c hc hτ) x t =
      ENNReal.ofReal (Real.sqrt c) * curvatureRadius S (p x) (parabolicTime τ c t) := by
  rw [curvatureRadius_parabolicSolution, curvatureRadius_localPullback S p hp hcover]

end RicciFlow.Bamler.Regularity
