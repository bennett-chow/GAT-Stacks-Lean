/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Kahler.AnticanonicalAtlasGauge
import RicciFlow.Geometry.Kahler.DeterminantChangeFrame
import RicciFlow.Geometry.Kahler.AnticanonicalTransition

/-! # The determinant gauge law for the actual Levi–Civita connection -/
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Kahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] IsManifold.complexToReal

/-- Differentiating the actual determinant transition gives the difference of
the two induced Levi–Civita connection forms. -/
theorem anticanonicalTransition_derivative
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (hJ : IsComplexParallel g)
    (q p : M) {x : M} (hq : x ∈ (chartAt E q).source)
    (hp : x ∈ (chartAt E p).source) (X : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (anticanonicalTransition (E := E) q p) x X =
      anticanonicalTransition (E := E) q p x *
        (leviCivitaDeterminantForm g q x X - leviCivitaDeterminantForm g p x X) := by
  let b := Module.finBasis ℂ E
  let P : Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ :=
    tangentTransitionMatrix b q p x
  let A := LinearMap.toMatrix b b (leviCivitaComplexForm hJ p hp X)
  let B := LinearMap.toMatrix b b (leviCivitaComplexForm hJ q hq X)
  have he (y : M) : anticanonicalTransition (E := E) q p y =
      Matrix.det (tangentTransitionMatrix b q p y) :=
    (LinearMap.det_toMatrix b _).symm
  have hi : IsUnit P.det := by
    rw [← he x]
    exact isUnit_iff_ne_zero.mpr (anticanonicalTransition_ne_zero q p x)
  have hj := DeterminantConnection.mvfderiv_det_eq_det_mul_trace 𝓘(ℝ, E)
    (tangentTransitionMatrix b q p)
    (mdifferentiableAt_tangentTransitionMatrix b p q hp hq) hi X
  have hD := mvfderiv_tangentTransitionMatrix_gauge b hJ p q hp hq X
  rw [hD] at hj
  have ht := Matrix.det_mul_trace_inv_mul_gauge P A B hi
  rw [show anticanonicalTransition (E := E) q p = _ from funext he,
    leviCivitaDeterminantForm_eq_trace hJ q hq X,
    leviCivitaDeterminantForm_eq_trace hJ p hp X]
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b]
  exact hj.trans ht

end RicciFlow.Geometry.Kahler
