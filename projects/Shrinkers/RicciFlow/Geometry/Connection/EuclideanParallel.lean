/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.CorrectionContraction
import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Euclidean
import DifferentialGeometry.Geometry.Connection.Product

/-! # Constant Euclidean directions are parallel, also in a product -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Connection
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A constant Euclidean vector field has zero covariant derivative. -/
theorem leviCivita_euclidean_const (w x v : V) :
    (LeviCivita (euclideanMetric (E := V))) (fun _ => w) x v = 0 := by
  have hc := const_cov_eq_contr (euclideanMetric (E := V)) x x v w
  rw [chartChristoffelContraction_euclideanMetric] at hc
  rw [LeviCivita_eq_leviCivitaConnectionOfMetric]
  exact hc

variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

/-- A constant horizontal Euclidean field stays parallel in a Riemannian product. -/
theorem leviCivita_euclidean_product_horizontal_const
    (h : SmoothRiemannianMetric J N) (a : V) (x : V × N)
    (v : TangentSpace (𝓘(ℝ, V).prod J) x) :
    (LeviCivita ((DifferentialGeometry.euclideanMetric (E := V)).prod h))
      (fun _ => (a, 0)) x v = 0 := by
  let Y : ContMDiffSection 𝓘(ℝ, V) V ∞ (TangentSpace 𝓘(ℝ, V) : V → Type _) :=
    ⟨fun _ => a, contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩
  let Z : ContMDiffSection J F ∞ (TangentSpace J : N → Type _) := 0
  have hc := leviCivita_productVectorField_apply
    (DifferentialGeometry.euclideanMetric (E := V)) h Y Z x v
  rw [← LeviCivita_eq_leviCivitaConnectionOfMetric,
    ← LeviCivita_eq_leviCivitaConnectionOfMetric,
    ← LeviCivita_eq_leviCivitaConnectionOfMetric] at hc
  have hz : (LeviCivita h) Z x.2 v.2 = 0 := by
    change (LeviCivita h) (0 : (q : N) → TangentSpace J q) x.2 v.2 = 0
    rw [CovariantDerivative.zero]
    rfl
  exact hc.trans (Prod.ext (leviCivita_euclidean_const a x.1 v.1) hz)

end DifferentialGeometry.Geometry.Connection
