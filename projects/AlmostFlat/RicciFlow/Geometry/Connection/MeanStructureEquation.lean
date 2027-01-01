/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.FrameStructureEquation
import RicciFlow.Geometry.Connection.BilinearCoordinates

/-! # Actual constant mean and fluctuation in the chart structure equation

The constant tensor is the negative of the genuine torsion mean in the
actual metric coframe. The residual is the negative coframe evaluation of
the genuine torsion fluctuation. This derives the structure equation with
exact signs, without presupposing Jacobi for the mean tensor.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
open DifferentialForm Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual metric coframe satisfies the exact approximate structure
equation with its genuine constant mean and genuine fluctuation residual.
Neither skewness nor Jacobi of a separate coefficient tensor is an input. -/
theorem metricFrameCoordinates_mean_structure_equation
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (b p : M)
    {z : E} (hz : z ∈ (extChartAt I p).target) (u v : E) :
    let q := metricFrameCoordinates g X hframe horth
    let T₀ := frameTensorMeanProjection g X hframe horth (frameTorsionForm g X)
    let B := -metricFrameBilinearCoordinates g X hframe horth b (T₀ b)
    let x := (extChartAt I p).symm z
    let d := mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z
    let r := -q x ((D.torsion x - T₀ x) (d u) (d v))
    let omega := oneFormInExtChart (fun x => (q x).toContinuousLinearMap) p
    fderiv ℝ omega z u v - fderiv ℝ omega z v u =
      -(B (omega z u) (omega z v) + r) := by
  intro q T₀ B x d r omega
  have h := metricFrameCoordinates_structure_equation g D X hframe horth hD p hz u v
  change fderiv ℝ omega z u v - fderiv ℝ omega z v u =
    q x (D.torsion x (d u) (d v)) at h
  rw [h]
  have hmean := metricFrameBilinearCoordinates_mean_eq g X hframe horth
    (frameTorsionForm g X) x b
  change metricFrameBilinearCoordinates g X hframe horth x (T₀ x) =
    metricFrameBilinearCoordinates g X hframe horth b (T₀ b) at hmean
  change q x (D.torsion x (d u) (d v)) =
    -((-metricFrameBilinearCoordinates g X hframe horth b (T₀ b))
      (q x (d u)) (q x (d v)) + -q x ((D.torsion x - T₀ x) (d u) (d v)))
  rw [← hmean]
  simp only [_root_.neg_apply, metricFrameBilinearCoordinates_apply, q,
    ContinuousLinearEquiv.symm_apply_apply, _root_.sub_apply, map_sub]
  abel

end DifferentialGeometry
