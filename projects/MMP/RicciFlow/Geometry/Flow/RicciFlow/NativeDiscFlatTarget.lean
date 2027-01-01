/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import RicciFlow.Analysis.Complex.SchwarzPotentialRealization
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscHeatLevels

/-! # Euclidean Hermitian targets for projective comparisons -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal

/-- Every finite complex inner product space with its Euclidean
metric has the canonical Kähler structure and zero curvature bound. -/
def nativeDiscFlatTargetContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F],
    let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
    let h := euclideanMetric (E := F)
    CanonicalKahlerPotential.IsKahler (E := F) h ∧ CurvedMapEnergy.TargetCurvatureBound h 0

open CanonicalKahler

/-- Polarization gives Hermitian symmetry. The model fundamental
form has constant coefficients and the curvature tensor vanishes. -/
theorem native_disc_flat_target : nativeDiscFlatTargetContract := by
  intro F _ _ _ hreal h
  have hj : Hermitian h := by
    intro z v w
    erw [canonicalJ_model, canonicalJ_model, euclideanMetric_inner, euclideanMetric_inner]
    change inner ℝ (Complex.I • (show F from v)) (Complex.I • (show F from w)) =
      inner ℝ (show F from v) (show F from w)
    have eq := norm_add_sq_real (Complex.I • (show F from v)) (Complex.I • (show F from w))
    rw [← smul_add, norm_smul, norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul,
      one_mul, norm_add_sq_real] at eq
    linarith only [eq]
  refine ⟨⟨hj, ?_⟩, le_rfl, ?_⟩
  · apply ContMDiffSection.ext
    intro z
    apply ContinuousAlternatingMap.ext
    intro v
    change DifferentialForm.exteriorDerivative (canonicalFundamentalForm h) z v = 0
    have hv : v = ![v 0, v 1, v 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hv, exteriorDerivative_model h hj z (show F from v 0) (show F from v 1)
      (show F from v 2)]
    let V := fun i => (show F from v i)
    change fderiv ℝ (fun _ : F => inner ℝ (Complex.I • V 1) (V 2)) z (V 0) +
      fderiv ℝ (fun _ : F => inner ℝ (Complex.I • V 2) (V 0)) z (V 1) +
      fderiv ℝ (fun _ : F => inner ℝ (Complex.I • V 0) (V 1)) z (V 2) = 0
    simp only [fderiv_const_apply]
    change (0 : ℝ) + 0 + 0 = 0
    simp only [zero_add]
  · intro z v w
    have hzero : h.inner z v (riemannOp (LeviCivita h) z v w w) = 0 := by
      rw [← metricRm04StandardAt_eq_inner_riemannOp, metricRm04StandardAt_apply]
      simp only [h, Geometry.euclideanMetric_metricRm04At_eq_zero]
      rfl
    rw [zero_mul, zero_mul, ← hzero]
    exact le_of_eq (real_inner_comm (show F from v) (show F from
      riemannOp (LeviCivita h) z v w w))

end DifferentialGeometry.PDE.RicciFlow
end
