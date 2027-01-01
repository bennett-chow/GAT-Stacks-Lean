/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.OpenCover
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Restriction

/-! # Gluing compatible local flow limits with complete slices -/
set_option autoImplicit false
noncomputable section
open Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
namespace RicciFlow.Pseudolocality.Compactness
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- Exactly compatible local solutions on one closed slab glue to an actual
global solution with the same terminal metric and curvature bound. Every
slice is complete when the common terminal metric is complete. An arbitrary
open cover suffices; an increasing exhaustion is a special case. -/
theorem exists_complete_solution_of_compatible_local_limits
    {a K : ℝ} (ha : a < 0)
    (g0 : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g0)
    {ι : Type*} (V : ι → Opens M) (hcover : ∀ x : M, ∃ k, x ∈ V k)
    (g : ∀ k, ℝ → SmoothRiemannianMetric I (V k))
    (hg : ∀ k, IsSolutionOn ({ base.metric := g k } :
      SolutionOn (I := I) (M := V k) (RealTimeInterval.closed a 0 ha.le)))
    (hcompat : ∀ k l t, t ∈ Icc a 0 →
      (g k t).restrictOpenOfSubset (inf_le_left : V k ⊓ V l ≤ V k) =
        (g l t).restrictOpenOfSubset (inf_le_right : V k ⊓ V l ≤ V l))
    (hzero : ∀ k, g k 0 = g0.restrictOpen (V k))
    (hcurv : ∀ k t, t ∈ Icc a 0 → ∀ x : V k, curvDerivNorm 0 (g k t) x ≤ K) :
    ∃ G : ℝ → SmoothRiemannianMetric I M,
      IsSolutionOn ({ base.metric := G } :
        SolutionOn (I := I) (M := M) (RealTimeInterval.closed a 0 ha.le)) ∧
      G 0 = g0 ∧
      (∀ k t, t ∈ Icc a 0 → (G t).restrictOpen (V k) = g k t) ∧
      (∀ t ∈ Icc a 0, ∀ x : M, curvDerivNorm 0 (G t) x ≤ K) ∧
      (∀ t ∈ Icc a 0, RiemannianMetricComplete (G t)) := by
  obtain ⟨G, hGsol, hG⟩ := exists_solution_of_compatible_open_cover V hcover g hg hcompat
  have hG0 : G 0 = g0 := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    obtain ⟨k, hk⟩ := hcover x
    exact congrArg (fun q : SmoothRiemannianMetric I (V k) => q.inner ⟨x, hk⟩ v w)
      ((hG k 0 ⟨ha.le, le_rfl⟩).trans (hzero k))
  have hbound (t : ℝ) (ht : t ∈ Icc a 0) (x : M) : curvDerivNorm 0 (G t) x ≤ K := by
    obtain ⟨k, hk⟩ := hcover x
    have hb := hcurv k t ht ⟨x, hk⟩
    rw [← hG k t ht, curvDerivNorm_restrictOpen] at hb
    exact hb
  refine ⟨G, hGsol, hG0, hG, hbound, ?_⟩
  intro t ht
  apply complete_of_curvature_bound
    ({ base.metric := G } : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a 0 ha.le))
    hGsol (a := a) (b := 0) (C := K ^ 2) (s := t) (t := 0)
    (fun _ h => h) (fun _ h => h) _ ht ⟨ha.le, le_rfl⟩
    (by change RiemannianMetricComplete (G 0); rwa [hG0])
  intro s hs x
  exact (Real.sqrt_le_iff.mp (hbound s hs x)).2

end RicciFlow.Pseudolocality.Compactness
