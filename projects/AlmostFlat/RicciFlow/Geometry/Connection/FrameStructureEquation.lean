/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.FrameCoordinatesChart
import RicciFlow.Geometry.Hodge.OneFormCoordinateDerivative
import RicciFlow.Geometry.Hodge.FrameTorsionProjection
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Actual metric coframes satisfy the torsion structure equation in charts

The coordinate derivative and connection torsion are the original geometric
objects. This bridge supplies the approximate structure equation used when
identifying the limiting bracket; no structure equation is assumed.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open DifferentialForm Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For the actual metric coframe of a parallel frame, its ordinary
antisymmetric chart derivative equals the coframe applied to actual torsion.
Consequently the Lie bracket convention in a zero-residual structure equation
is the negative of these torsion coefficients. -/
theorem metricFrameCoordinates_structure_equation
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (p : M) {z : E} (hz : z ∈ (extChartAt I p).target) (u v : E) :
    let q := metricFrameCoordinates g X hframe horth
    let omega := oneFormInExtChart (fun x => (q x).toContinuousLinearMap) p
    fderiv ℝ omega z u v - fderiv ℝ omega z v u =
      q ((extChartAt I p).symm z)
        (D.torsion ((extChartAt I p).symm z)
          (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z u)
          (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z v)) := by
  let q := metricFrameCoordinates g X hframe horth
  let omega := oneFormInExtChart (fun x => (q x).toContinuousLinearMap) p
  have hd : DifferentiableAt ℝ omega z :=
    ((contDiffOn_metricFrameCoordinates_in_chart g X hframe horth p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by simp)
  apply PiLp.ext
  intro i
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
  let α := coefficientRepresenter g X 1 (fun _ => i)
  have he : (fun y => L.comp (omega y)) = oneFormInExtChart (toCotangent α) p := by
    funext y
    apply ContinuousLinearMap.ext
    intro a
    change (q ((extChartAt I p).symm y)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm y a)) i =
        toCotangent α ((extChartAt I p).symm y)
          (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm y a)
    rw [metricFrameCoordinates_apply, toCotangent_apply, coefficientRepresenter_apply,
      Matrix.det_fin_one]
    exact (g.symm _ _ _).symm
  have hproj (a b : E) : (fderiv ℝ omega z a b) i =
      fderiv ℝ (oneFormInExtChart (toCotangent α) p) z a b := by
    rw [← he, fderiv_clm_comp (differentiableAt_const L) hd]
    simp [L]
  change (fderiv ℝ omega z u v) i - (fderiv ℝ omega z v u) i = _
  rw [hproj, hproj, fderiv_oneFormInExtChart_sub α p hz, metricFrameCoordinates_apply]
  have hh := frameTensor_inner g X horth (frameTorsionForm g X)
    ((extChartAt I p).symm z)
    (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z u)
    (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z v) i
  rw [frameTensor_torsionForm g D X hframe horth hD] at hh
  exact hh.symm

end DifferentialGeometry
