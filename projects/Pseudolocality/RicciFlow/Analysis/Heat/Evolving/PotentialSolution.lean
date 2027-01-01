/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.CompactComparison
import RicciFlow.Geometry.Operator.ScalarGenerator

/-!
# Classical solutions with a potential and compact uniqueness

The solution class asks only for joint continuity through the closed endpoints,
C2 spatial slices at interior times, and the actual canonical heat derivative.
It places no spatial regularity on the original initial input. Compact comparison
proves order preservation and uniqueness for continuous potentials.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic RicciFlow.Geometry.Operator
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]

/-- The natural finite-regularity classical solution class for the actual
canonical generator, with only a continuous initial trace. -/
structure IsPotentialHeatSolution (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) (a b : ℝ) (φ : M → ℝ) (u : ℝ → M → ℝ) : Prop where
  /-- Joint continuity includes both original time endpoints. -/
  continuous : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ)
  /-- Spatial C2 regularity is required only at interior times. -/
  spatialC2 : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t)
  /-- The derivative is the actual canonical Laplacian minus the original potential. -/
  equation : ∀ t ∈ Ioo a b, ∀ x,
    HasDerivAt (fun r => u r x) (laplacianSubPotential (g t) (Q t) (u t) x) t
  /-- The original initial input is attained exactly. -/
  initial : ∀ x, u a x = φ x

omit [I.Boundaryless] [CompactSpace M] in
/-- Subtraction preserves the actual equation and subtracts the original data. -/
theorem IsPotentialHeatSolution.sub
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {φ ψ : M → ℝ} {u v : ℝ → M → ℝ}
    (hu : IsPotentialHeatSolution g Q a b φ u)
    (hv : IsPotentialHeatSolution g Q a b ψ v) :
    IsPotentialHeatSolution g Q a b (φ - ψ) (fun t => u t - v t) where
  continuous := hu.continuous.sub hv.continuous
  spatialC2 := fun t ht => (hu.spatialC2 t ht).sub (hv.spatialC2 t ht)
  equation := fun t ht x => by
    have h := (hu.equation t ht x).sub (hv.equation t ht x)
    have he := congrFun (laplacianSubPotential_sub (g t) (Q t)
      (hu.spatialC2 t ht) (hv.spatialC2 t ht)) x
    exact h.congr_deriv he.symm
  initial := fun x => by simp only [Pi.sub_apply, hu.initial x, hv.initial x]

variable [T2Space M]

/-- Nonnegative data give a nonnegative original classical solution throughout
the closed interval. The potential lower bound is derived from compact continuity. -/
theorem IsPotentialHeatSolution.nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {φ : M → ℝ} {u : ℝ → M → ℝ}
    (hu : IsPotentialHeatSolution g Q a b φ u)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ univ))
    (hφ : ∀ x, 0 ≤ φ x) : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x := by
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    ⟨g, fun t => LeviCivita (g t), fun t => LeviCivita_isMetricCompatible (g t)⟩
  obtain ⟨c, hc⟩ := (isCompact_Icc.prod isCompact_univ).bddBelow_image hQ
  apply compact_potential_supersolution_nonneg G a b (-c) Q u hu.continuous hu.spatialC2
    (fun t ht x => (hu.equation t ht x).differentiableAt)
  · intro t ht x
    have h := hc ⟨(t, x), ⟨⟨ht.1.le, ht.2.le⟩, mem_univ _⟩, rfl⟩
    change c ≤ Q t x at h
    simpa only [neg_neg] using h
  · intro t ht x
    rw [(hu.equation t ht x).deriv]
    change 0 ≤ (laplacian (LeviCivita (g t)) (g t) (u t) x - Q t x * u t x) -
      laplacian (LeviCivita (g t)) (g t) (u t) x + Q t x * u t x
    linarith
  · intro x
    rw [hu.initial]
    exact hφ x

/-- Compact comparison preserves the order of the original continuous data. -/
theorem IsPotentialHeatSolution.le
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {φ ψ : M → ℝ} {u v : ℝ → M → ℝ}
    (hu : IsPotentialHeatSolution g Q a b φ u)
    (hv : IsPotentialHeatSolution g Q a b ψ v)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ univ))
    (hφψ : ∀ x, φ x ≤ ψ x) : ∀ t ∈ Icc a b, ∀ x, u t x ≤ v t x := by
  have h := (hv.sub hu).nonneg hQ (fun x => sub_nonneg.mpr (hφψ x))
  intro t ht x
  exact sub_nonneg.mp (h t ht x)

/-- There is at most one original classical solution with the prescribed data.
No smooth initial value, connectedness or time regularity of the metric is assumed. -/
theorem IsPotentialHeatSolution.unique
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {φ : M → ℝ} {u v : ℝ → M → ℝ}
    (hu : IsPotentialHeatSolution g Q a b φ u)
    (hv : IsPotentialHeatSolution g Q a b φ v)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ univ)) :
    ∀ t ∈ Icc a b, ∀ x, u t x = v t x := by
  intro t ht x
  exact le_antisymm (hu.le hv hQ (fun _ => le_rfl) t ht x)
    (hv.le hu hQ (fun _ => le_rfl) t ht x)

end RicciFlow.Analysis.Heat.Evolving
