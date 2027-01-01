/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelTwoSheet
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import DifferentialGeometry.Geometry.Metric.OrientationCover
import DifferentialGeometry.Topology.Manifold.OrientationCoverComponents

/-! # Both lifted poles on the canonical tangent-orientation cover

The lift metric is canonical. The two actual evolving heat kernels are inputs;
this theorem proves their ordinary-volume density identity, rather than
assuming it. It does not assert kernel existence on a disconnected cover.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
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

/-- For the canonical orientation-cover metric, the actual two lifted
terminal-pole densities sum to the actual base density. No volume normalization
by the covering degree is used. -/
theorem IsEvolvingHeatKernel.two_pole_sum_orientation_cover
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {K : KernelFunction M}
    {KLift : KernelFunction (tangentOrientationCover (M := M) hdim)}
    {a b s t : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (hLift : IsEvolvingHeatKernel (fun r => tangentOrientationMetric (g r) hdim) a b KLift)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (q y : tangentOrientationCover (M := M) hdim) :
    KLift q t y s + KLift (tangentOrientationDeck hdim q) t y s =
      K (tangentOrientationProjection hdim q) t (tangentOrientationProjection hdim y) s := by
  exact hK.two_pole_sum_of_two_sheet_local_isometry hLift has hst htb
    (tangentOrientationProjection_isLocalDiffeomorph hdim)
    (fun r _ => tangentOrientationMetric_inner (g r) hdim)
    (tangentOrientationDeckDiffeomorph hdim)
    (tangentOrientationDeck_involutive hdim) (tangentOrientationDeck_ne_self hdim)
    (tangentOrientationDeck_projects hdim)
    (fun x y h => tangentOrientation_fiber_cases hdim x y h.symm)
    (fun r _ y v w => (tangentOrientationDeck_isometry (g r) hdim y v w).symm) q y

/-- The same actual two-pole identity after the canonical parabolic density
rescaling with terminal time zero. This is the double-cover branch of the
normalization comparison's density law, including its dimensional factor. -/
theorem IsEvolvingHeatKernel.two_pole_sum_orientation_cover_rescaled
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M}
    {KLift : KernelFunction (tangentOrientationCover (M := M) hdim)}
    {a b c s : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (hLift : IsEvolvingHeatKernel (fun r => tangentOrientationMetric (g r) hdim) a b KLift)
    (hc : 0 < c) (has : c * (a - b) ≤ s) (hs : s < 0)
    (q y : tangentOrientationCover (M := M) hdim) :
    Pseudolocality.rescaledKernel (Module.finrank ℝ E) KLift c b q 0 y s +
      Pseudolocality.rescaledKernel (Module.finrank ℝ E) KLift c b
        (tangentOrientationDeck hdim q) 0 y s =
      c ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        K (tangentOrientationProjection hdim q) b
          (tangentOrientationProjection hdim y) (b + s / c) := by
  have has' : a ≤ b + s / c := by
    have hh : a - b ≤ s / c := (le_div_iff₀ hc).mpr (by nlinarith only [has])
    linarith only [hh]
  have hs' : b + s / c < b := add_lt_of_neg_right b (div_neg_of_neg_of_pos hs hc)
  have heq := IsEvolvingHeatKernel.two_pole_sum_orientation_cover hdim hK hLift
    has' hs' le_rfl q y
  simp only [Pseudolocality.rescaledKernel, zero_div, add_zero]
  rw [← mul_add, heq]

end RicciFlow.Analysis.Heat.Evolving
