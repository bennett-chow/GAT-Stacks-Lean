/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.ChartLieDerivative
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCompactTwist

/-! # Time derivative of a lowered connection component -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open FCapacityCanonicalApproximation

/-- The chart equation is required in a spatial neighborhood of z.
All three vectors in the lowered component are frozen in time. -/
def nativeDiscJetRateContract : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (U : Set V) (G : ℝ → V → V →L[ℝ] V →L[ℝ] ℝ) (t : ℝ) (z : V)
    (F : V → V → V → ℝ), z ∈ U → (∀ᶠ r in 𝓝 t, nativePositiveChart U (G r)) →
    (∀ u w : V, ContDiffAt ℝ ∞ (fun p : ℝ × V => G p.1 p.2 u w) (t, z)) →
    (∀ u w : V, ∀ᶠ p in 𝓝 z, HasDerivAt (fun r => G r p u w) (-(F u w p)) t) →
    ∀ a d v : V, HasDerivAt (fun r => 2 * G r z (nativeKahlerGamma (G r) z v d) a)
      (-(fderiv ℝ (F a d) z v + fderiv ℝ (F (Complex.I • a) d) z (Complex.I • v))) t

open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open private hasDerivAt_fderiv_comm_at' from
DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.ChartLieDerivative
open private component_point fieldTerm from RicciFlow.Geometry.Flow.RicciFlow.NativeAffineComponent

private lemma lowered_rate_aux {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (U : Set V) (G : V → V →L[ℝ] V →L[ℝ] ℝ)
    (z : V) (hz : z ∈ U) (hG : nativePositiveChart U G) (a d v : V) :
    2 * G z (nativeKahlerGamma G z v d) a =
      fderiv ℝ (fun p => G p a d) z v +
      fderiv ℝ (fun p => G p (Complex.I • a) d) z (Complex.I • v) := by
  have hj (w : V) : nativeAffineJet (fun _ => w) 0 :=
    ⟨fun p => hasFDerivAt_const w p, fun _ => by simp⟩
  have h := component_point G U hG z hz (fun _ => a) (fun _ => d) (fun _ => v) 0 0
    (hj a) (hj d)
  simpa only [fieldTerm, nativeConnectionComponent, _root_.zero_apply,
    _root_.map_zero, mul_zero, add_zero] using h.symm

/-- Commute only the scalar coordinate derivatives. The
lowered identity holds for each nearby time on the same chart. -/
theorem native_disc_jet_rate : nativeDiscJetRateContract := by
  intro V _ _ _ U G t z F hz hG hsm htime a d v
  have h (u w y : V) : HasDerivAt (fun r => fderiv ℝ (fun p => G r p u w) z y)
      (-(fderiv ℝ (F u w) z y)) t := by
    have he : (fun p => deriv (fun r => G r p u w) t) =ᶠ[𝓝 z] fun p => -(F u w p) := by
      filter_upwards [htime u w] with p hp using hp.deriv
    have h₀ := hasDerivAt_fderiv_comm_at' (fun p : ℝ × V => G p.1 p.2 u w) t z y (hsm u w)
    change HasDerivAt _ (fderiv ℝ (fun p => deriv (fun r => G r p u w) t) z y) _ at h₀
    rw [he.fderiv_eq, fderiv_fun_neg, _root_.neg_apply] at h₀
    exact h₀
  rw [neg_add]
  apply ((h a d v).add (h (Complex.I • a) d (Complex.I • v))).congr_of_eventuallyEq
  filter_upwards [hG] with r hr using lowered_rate_aux U (G r) z hz hr a d v

end DifferentialGeometry.PDE.RicciFlow
end
