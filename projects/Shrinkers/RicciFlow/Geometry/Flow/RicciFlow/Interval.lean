/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.JointRegularity
import RicciFlow.Geometry.Metric.Family.EndpointRegularity

/-!
# Actual Ricci flows on a time set

The input retains local smooth extensions of actual metric coefficients and the Ricci
flow equation, including one-sided derivatives at interval endpoints. No kernel,
entropy, curvature estimate, or compactness conclusion is part of this predicate.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Joint smoothness and the actual metric evolution equation on the given time set. -/
structure IsRicciFlowOn (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) : Prop where
  metric_local_extension : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J
  equation : ∀ t ∈ J, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun s => (g s).inner x v w)
      (-2 * ricciTensor (I := I) (g t) x v w) J t

/-- A genuine smooth Ricci flow supplies the pinned foundation's analytic solution
interface. All of that interface's regularity fields are derived. -/
theorem IsRicciFlowOn.isSolutionOn {g : ℝ → SmoothRiemannianMetric I M}
    {D : RealTimeInterval} (hg : IsRicciFlowOn g D.carrier)
    (hD : UniqueDiffOn ℝ D.carrier) :
    DifferentialGeometry.PDE.RicciFlow.IsSolutionOn
      ({ base := { metric := g } } : DifferentialGeometry.PDE.RicciFlow.SolutionOn D) :=
  DifferentialGeometry.PDE.RicciFlow.isSolutionOn_of_joint_metric D hD g
    hg.metric_local_extension.contMDiffOn (fun t ht => hg.equation t (D.regular_subset ht))

/-- Restriction keeps the same metrics and the same Ricci tensor. -/
theorem IsRicciFlowOn.mono {g : ℝ → SmoothRiemannianMetric I M} {J K : Set ℝ}
    (hg : IsRicciFlowOn g J) (hKJ : K ⊆ J) : IsRicciFlowOn g K where
  metric_local_extension := hg.metric_local_extension.mono hKJ
  equation := fun t ht x v w => (hg.equation t (hKJ ht) x v w).mono hKJ

end RicciFlow.Geometry.Flow
