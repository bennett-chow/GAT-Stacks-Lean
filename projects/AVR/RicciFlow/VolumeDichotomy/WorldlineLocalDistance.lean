/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineChartDistance
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.Metric.DistancePullback

/-! # Genuine distance decrease after transporting a sufficiently large patch

The carrier is an open subset of the initial slice. The later map is a genuine
local diffeomorphism and the flowing metric is its actual pullback. This gives
the minimizing-path transport estimate without assuming a global ordinary flow.
-/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RegularSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ F] [RegularSpace M] in
/-- Transporting a large enough initial metric ball through an actual local flow
makes the later ambient distance no larger than the initial whole-slice distance. -/
theorem worldline_distance_le_initial_of_local_flow
    (g₀ : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {g : ℝ → SmoothRiemannianMetric I U} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) (hT : Convex ℝ T)
    (hRic : ∀ t ∈ T, ∀ x : U, ∀ v : TangentSpace I x, 0 ≤ ricciTensor (g t) x v v)
    {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) (hst : s ≤ t)
    (hstart : g s = g₀.restrictOpen U)
    (h : SmoothRiemannianMetric J N) (φ : U → N)
    (hφ : IsLocalDiffeomorph I J ∞ φ) (hpull : localPullMetric h φ hφ = g t)
    (p : M) (c : ℝ≥0) (hball : {q | riemannianEDistOf g₀ p q < c} ⊆ U)
    (x y : U) (hx : riemannianEDistOf g₀ p x < (c/3 : ℝ≥0))
    (hy : riemannianEDistOf g₀ p y < (c/3 : ℝ≥0)) :
    riemannianEDistOf h (φ x) (φ y) ≤ riemannianEDistOf g₀ x y := by
  have hmap := edistOf_le_of_quad_of_localDiffeomorph
    (localPullMetric h φ hφ) h φ hφ (c := 1) zero_lt_one
    (fun z v => by rw [localPullMetric_inner, one_mul]) x y
  simp only [Real.sqrt_one, ENNReal.ofReal_one, one_mul, hpull] at hmap
  calc riemannianEDistOf h (φ x) (φ y) ≤ riemannianEDistOf (g t) x y := hmap
    _ ≤ riemannianEDistOf (g s) x y :=
      edist_antitoneOn_of_nonneg_ricci hg hT hRic x y hs ht hst
    _ = riemannianEDistOf g₀ x y := by
      rw [hstart]
      exact riemannianEDistOf_restrictOpen_eq_of_ball_subset g₀ U p c hball x y hx hy

end RicciFlow.VolumeDichotomy
