/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.FrameCoordinates
import RicciFlow.Geometry.Hodge.OneFormCoordinates
import RicciFlow.Geometry.Hodge.FrameMeanRepresenters

/-! # Smooth actual chart coefficients of a metric coframe -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
open DifferentialForm Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The metric frame coordinates pulled back by the actual inverse chart
are smooth on its target. -/
theorem contDiffOn_metricFrameCoordinates_in_chart
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (p : M) :
    ContDiffOn ℝ ∞ (oneFormInExtChart
      (fun x => (metricFrameCoordinates g X hframe horth x).toContinuousLinearMap) p)
      (extChartAt I p).target := by
  let omega := oneFormInExtChart
    (fun x => (metricFrameCoordinates g X hframe horth x).toContinuousLinearMap) p
  have hc (i : ι) : ContDiffOn ℝ ∞
      (oneFormInExtChart (toCotangent (coefficientRepresenter g X 1 (fun _ => i))) p)
      (extChartAt I p).target := contDiffOn_oneFormInExtChart _ p
  apply contMDiffOn_iff_contDiffOn.mp
  intro z hz
  apply contMDiffWithinAt_clm_of_pointwise
  intro v
  have hp : ContDiffWithinAt ℝ ∞ (fun y i => omega y v i) (extChartAt I p).target z := by
    apply contDiffWithinAt_pi.mpr
    intro i
    have hh := ((hc i).clm_apply (contDiffOn_const (c := v))) z hz
    convert hh using 1
    funext y
    change (metricFrameCoordinates g X hframe horth ((extChartAt I p).symm y)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm y v)) i =
      toCotangent (coefficientRepresenter g X 1 (fun _ => i)) ((extChartAt I p).symm y)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm y v)
    rw [metricFrameCoordinates_apply, toCotangent_apply, coefficientRepresenter_apply,
      Matrix.det_fin_one]
    exact (g.symm _ _ _).symm
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.contDiff.contMDiff.contMDiffAt
    |>.comp_contMDiffWithinAt z (contMDiffWithinAt_iff_contDiffWithinAt.mpr hp)

end DifferentialGeometry
