/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedEnds.Cover
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.Uniform

/-! The Cartesian lift of a buffered radial coordinate change and its pulled-back metric. -/
noncomputable section
open Set Manifold Metric Filter
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- A fixed Cartesian coordinate change with small first and second derivatives of
its difference from the identity preserves C¹ closeness of the actual lifted metric. -/
theorem exists_shell_coordinate_metric_bound : ∃ C ≥ (1:ℝ),
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (Q : RoundSphereQuotient V 3)
      (T : PartialDiffeomorph J J (positiveRadius × Q.Q) (positiveRadius × Q.Q) ∞)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) (F : V → V) (x : V)
      (η : ℝ), 0 ≤ η → η ≤ 1 → ContDiff ℝ ∞ F → F x ≠ 0 →
      roundShellCover Q (F x) ∈ e.source →
      T ∘ roundShellCover Q =ᶠ[𝓝 x] roundShellCover Q ∘ F →
      let A := pullbackMetricCoefficients g (e ∘ roundShellCover Q)
      ‖A (F x) - cartesianFlatMetric‖ ≤ η → ‖fderiv ℝ A (F x)‖ ≤ η →
      ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ V‖ ≤ η → ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ η →
      let B := pullbackMetricCoefficients g ((T.trans e) ∘ roundShellCover Q)
      ‖B x - cartesianFlatMetric‖ ≤ C * η ∧ ‖fderiv ℝ B x‖ ≤ C * η := by
  obtain ⟨C,hC,H⟩ := exists_cartesian_metric_jet_bound
  refine ⟨C,hC,?_⟩
  intro M _ _ _ g Q T e F x η hη hη₁ hF hx hsrc hmark A h₀ h₁ h₂ h₃ B
  let U := {z : V | z ≠ 0 ∧ roundShellCover Q z ∈ e.source}
  obtain ⟨hU,hs⟩ := cartesian_shell_map_domain Q e
  have hxU : F x ∈ U := ⟨hx,hsrc⟩
  have hdA := ((contDiffOn_pullback_metric_coefficients g hU hs).contDiffAt
    (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hp := H A F (LinearIsometryEquiv.refl ℝ V) x η hη hη₁ hdA hF.contDiffAt h₀ h₁ h₂ h₃
  have he : (fun z => e (roundShellCover Q (F z))) =ᶠ[𝓝 x] (T.trans e) ∘ roundShellCover Q :=
    hmark.symm.fun_comp e
  let G := fun z => (A (F z)).bilinearComp (fderiv ℝ F z) (fderiv ℝ F z)
  have hg : G =ᶠ[𝓝 x] B := by
    filter_upwards [he.eventuallyEq_nhds,hF.continuous.continuousAt.preimage_mem_nhds
      (hU.mem_nhds hxU)] with y hy hyU
    ext u v
    exact pullbackMetricCoefficients_fderiv_of_eventuallyEq g (hF.differentiable (by simp) y)
      ((hs.contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp)) hy u v
  rw [← hg.eq_of_nhds,← hg.fderiv_eq]
  exact hp

end DifferentialGeometry.FourManifold
