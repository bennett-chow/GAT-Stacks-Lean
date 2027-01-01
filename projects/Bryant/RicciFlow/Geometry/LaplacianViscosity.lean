/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Laplacian.Comparison
import DifferentialGeometry.Geometry.Operator.Laplacian.Barrier
import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Formula

/-!
# Viscosity upper bounds for the Laplacian

The bound `Δ_g f ≤ c` at a point, for a function `f` that need not be differentiable, in the
viscosity sense with test functions touching `f` from below (the supersolution sense for
`Δ_g f ≤ c`):

- `IsLaplacianLEViscosityAt g f c x`: every globally smooth `w` with `w - f` locally maximal at
  `x` satisfies `Δ_g w (x) ≤ c`;
- `isLaplacianLEViscosityAt_of_isLaplacianLEBarrierAt`: smooth upper barriers in the sense of the
  pinned DifferentialGeometry library (`IsLaplacianLEBarrierAt`) give viscosity bounds;
- `IsLaplacianLEViscosityAt.nonneg_of_isLocalMin`: at a local minimum of `f`, a viscosity bound
  `Δ_g f ≤ c` forces `0 ≤ c` (test with a constant function).
-/

open Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- **Viscosity upper bound for the Laplacian.** `Δ_g f ≤ c` at `x` in the viscosity sense:
every globally smooth function `w` such that `w - f` has a local maximum at `x` satisfies
`Δ_g w (x) ≤ c`. -/
def IsLaplacianLEViscosityAt (g : SmoothRiemannianMetric I M) (f : M → ℝ) (c : ℝ) (x : M) :
    Prop :=
  ∀ w : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ w → IsLocalMax (fun y => w y - f y) x →
    laplacian (LeviCivita g) g w x ≤ c

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
/-- The Levi-Civita connection of a smooth metric is compatible with the metric. -/
theorem leviCivita_isMetricCompatible (g : SmoothRiemannianMetric I M) :
    IsMetricCompatible (I := I) (LeviCivita (I := I) g) g := by
  simpa only [LeviCivita] using leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
/-- **Barriers give viscosity bounds.** A function with smooth upper barriers of Laplacian at
most `c + ε` for every `ε > 0` at `x` (DifferentialGeometry's `IsLaplacianLEBarrierAt`) has
`Δ f ≤ c` at `x` in the viscosity sense. -/
theorem isLaplacianLEViscosityAt_of_isLaplacianLEBarrierAt {g : SmoothRiemannianMetric I M}
    {f : M → ℝ} {c : ℝ} {x : M}
    (h : IsLaplacianLEBarrierAt (I := I) g f c x) : IsLaplacianLEViscosityAt g f c x := by
  intro w hw hmax
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨φ, hφ, hφx, hfφ, hlap⟩ := h ε hε
  have hmin : IsLocalMin (fun y => φ y - w y) x := by
    filter_upwards [hfφ, hmax] with y hy hmy
    change φ x - w x ≤ φ y - w y
    rw [hφx]
    linarith
  have hcmp := laplacian_le_of_isLocalMin_sub (LeviCivita g) g (leviCivita_isMetricCompatible g)
    (BoundarylessManifold.isInteriorPoint (I := I)) (hφ.of_le (by simp)) ((hw x).of_le (by simp))
    hmin
  linarith

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
/-- **A viscosity bound at a local minimum is nonnegative.** If `Δ_g f ≤ c` holds at `x` in the
viscosity sense and `f` has a local minimum at `x`, then `0 ≤ c`: the constant function `f x`
touches `f` from below at `x` and has Laplacian `0`. -/
theorem IsLaplacianLEViscosityAt.nonneg_of_isLocalMin {g : SmoothRiemannianMetric I M}
    {f : M → ℝ} {c : ℝ} {x : M} (h : IsLaplacianLEViscosityAt g f c x) (hmin : IsLocalMin f x) :
    0 ≤ c := by
  have hc := h (fun _ => f x) contMDiff_const (by
    filter_upwards [hmin] with y hy
    simp only [sub_self, sub_nonpos]
    exact hy)
  rwa [laplacian_const] at hc

end RicciFlow.Geometry

end
