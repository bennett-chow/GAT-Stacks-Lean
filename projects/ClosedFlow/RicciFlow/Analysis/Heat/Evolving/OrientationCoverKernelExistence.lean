/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OrientationCoverKernel
import RicciFlow.Analysis.Heat.Evolving.CompactKernel
import RicciFlow.Geometry.Metric.Family.EndpointPullback
import RicciFlow.Bamler.Entropy.CoveringNashLocalIsometry

/-! # Constructing the kernel on a connected orientation double cover

For a closed nonorientable source and a genuinely locally smooth metric slab,
the canonical lift metric has a proved compact evolving heat kernel. Its
ordinary-volume two-pole identity and pointed Nash comparison are conclusions.
The local metric hypothesis is retained explicitly; bare interior Ricci
regularity does not assert endpoint extensions on an arbitrary kernel slab.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
variable (hdim : Module.finrank ℝ E = n)
local instance : ChartedSpace E (tangentOrientationCover (M := M) hdim) :=
  tangentOrientationChartedSpace hdim
local instance : IsManifold 𝓘(ℝ, E) ∞ (tangentOrientationCover (M := M) hdim) :=
  tangentOrientation_isManifold hdim
local instance : T2Space (tangentOrientationCover (M := M) hdim) :=
  tangentOrientationCover_t2Space hdim
local instance : CompactSpace (tangentOrientationCover (M := M) hdim) :=
  tangentOrientationCover_compactSpace hdim

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M] in
/-- Local endpoint extensions pull back to the canonical orientation metric
on the same actual nondegenerate slab. -/
theorem MetricFamilyLocallySmoothOn.orientation_cover
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a < b) :
    MetricFamilyLocallySmoothOn (fun r => tangentOrientationMetric (g r) hdim) a b := by
  exact RicciFlow.Geometry.Metric.Family.locallySmoothOn_of_pullback_inner g hab hg
    (fun r => tangentOrientationMetric (g r) hdim) (tangentOrientationProjection hdim)
    (tangentOrientationProjection_isLocalDiffeomorph hdim).contMDiff
    (fun r _ => tangentOrientationMetric_inner (g r) hdim)

/-- The actual lifted kernel is constructed on the connected orientation cover
of a nonorientable closed source. Both the sum over lifted poles and the
pointed entropy inequality refer to this same constructed kernel. -/
theorem exists_orientation_cover_kernel_with_two_pole_identity
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M}
    {a b : ℝ} (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b)
    (hK : IsEvolvingHeatKernel g a b K)
    (hno : ¬ ∃ o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin n),
      DifferentialGeometry.VectorBundle.IsCompatibleOrientation (F := E)
        (TangentSpace 𝓘(ℝ, E)) o) :
    ∃ KLift : KernelFunction (tangentOrientationCover (M := M) hdim),
      IsEvolvingHeatKernel (fun r => tangentOrientationMetric (g r) hdim) a b KLift ∧
      (∀ s t, a ≤ s → s < t → t ≤ b →
        ∀ q y : tangentOrientationCover (M := M) hdim,
          KLift q t y s + KLift (tangentOrientationDeck hdim q) t y s =
            K (tangentOrientationProjection hdim q) t
              (tangentOrientationProjection hdim y) s) ∧
      (∀ s t, a ≤ s → s < t → t ≤ b →
        ∀ q : tangentOrientationCover (M := M) hdim,
          RicciFlow.Bamler.Entropy.pointedNashEntropy g K s t
              (tangentOrientationProjection hdim q) ≤
            RicciFlow.Bamler.Entropy.pointedNashEntropy
              (fun r => tangentOrientationMetric (g r) hdim) KLift s t q) := by
  let := tangentOrientationCover_connected_of_nonorientable hdim hno
  obtain ⟨KLift, hLift, _⟩ := exists_unique_evolving_heat_kernel a b hab
    (fun r => tangentOrientationMetric (g r) hdim)
        (MetricFamilyLocallySmoothOn.orientation_cover hdim hg hab)
  refine ⟨KLift, hLift, ?_, ?_⟩
  · intro s t has hst htb q y
    exact IsEvolvingHeatKernel.two_pole_sum_orientation_cover hdim hK hLift has hst htb q y
  · intro s t has hst htb q
    exact RicciFlow.Bamler.Entropy.pointedNashEntropy_le_of_timewise_local_isometry
      hK hLift has hst htb (tangentOrientationProjection_isLocalDiffeomorph hdim)
      (fun r _ => tangentOrientationMetric_inner (g r) hdim) q

end RicciFlow.Analysis.Heat.Evolving
