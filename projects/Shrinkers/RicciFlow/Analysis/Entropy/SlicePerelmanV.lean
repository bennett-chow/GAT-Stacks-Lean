/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.PerelmanV

/-! # The canonical Perelman density on an actual metric slice -/
set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ContDiff Manifold
namespace RicciFlow.Analysis.Entropy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Slice form of the existing Perelman density, with actual scalar curvature,
actual Levi-Civita Laplacian and the existing canonical normalized potential. -/
def slicePerelmanV (g : SmoothRiemannianMetric I M) (u : M → ℝ) (τ : ℝ) (x : M) : ℝ :=
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  (τ * (2 * laplacian (LeviCivita g) g f x -
    g.inner x (gradientFun g f x) (gradientFun g f x) + metricScalarAt g x) +
    f x - (Module.finrank ℝ E : ℝ)) * u x

/-- This slice definition is exactly the existing family Perelman density
whenever that family's connection is the actual Levi-Civita connection. -/
theorem slicePerelmanV_eq_perelmanV
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (u : ℝ → M → ℝ) (τ : ℝ)
    (hconn : G.connection τ = LeviCivita (G.metric τ)) :
    slicePerelmanV (G.metric τ) (u τ) τ =
      perelmanV G (fun t => metricScalarAt (G.metric t)) u τ := by
  funext x
  unfold slicePerelmanV perelmanV laplacianAt gradientAt
  rw [hconn]

omit [TopologicalSpace M] in
/-- Positive backward time and positive density give the exact logarithmic
normalization used in the local entropy identity. -/
theorem perelmanPotential_eq_neg_log {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ∀ x, 0 < u x) :
    perelmanPotential n τ u = fun x => -Real.log (u x) -
      (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) := by
  funext x
  unfold perelmanPotential
  rw [Real.log_div (hu x).ne' (prefactor_pos n hτ).ne', log_prefactor n hτ]
  ring

/-- The slice density has exactly the source formula for every positive
smooth or nonsmooth input density; no differential equation is assumed. -/
theorem slicePerelmanV_eq_explicit (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ∀ x, 0 < u x) {τ : ℝ} (hτ : 0 < τ) :
    slicePerelmanV g u τ =
      let f := fun x => -Real.log (u x) -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * τ)
      fun x => (τ * (2 * laplacian (LeviCivita g) g f x -
        g.inner x (gradientFun g f x) (gradientFun g f x) + metricScalarAt g x) +
        f x - (Module.finrank ℝ E : ℝ)) * u x := by
  unfold slicePerelmanV
  rw [perelmanPotential_eq_neg_log hτ hu]

end RicciFlow.Analysis.Entropy
