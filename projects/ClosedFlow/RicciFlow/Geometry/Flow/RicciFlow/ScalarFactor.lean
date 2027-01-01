/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ScalarPreservation

/-!
# Positivity of the scalar polynomial factor

An actual nonempty positive-dimensional compact Ricci flow with initial
scalar curvature bounded below by `c` has positive factor `n-c*(t-a)`
on its entire closed slab. This is a consequence of the sharp scalar
Riccati denominator, for either sign of `c`; it is not an extra analytic
hypothesis on the heat kernel or its entropy.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The scalar factor used in the polynomial kernel coefficient is strictly
positive on a genuine closed Ricci-flow slab. Nonemptiness is essential for
this numerical assertion; no connectedness or kernel assumption is used. -/
theorem scalar_polynomial_factor_pos [Nonempty M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b c : ℝ} (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hinit : ∀ x, c ≤ S.scalar a x) :
    ∀ t ∈ Icc a b, 0 < (Module.finrank ℝ E : ℝ) - c * (t - a) := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  intro t ht
  have hd := (scalar_lower_bound_slab S hS hslab hregular hinit t ht).1
  change 0 < 1 - (2 / n) * c * (t - a) at hd
  have hc : n * (2 / n) = (2 : ℝ) := by
    rw [mul_comm, div_mul_cancel₀ _ hn.ne']
  have he : n * (1 - (2 / n) * c * (t - a)) = n - 2 * c * (t - a) := by
    calc
      n * (1 - (2 / n) * c * (t - a)) = n - (n * (2 / n)) * c * (t - a) := by ring
      _ = n - 2 * c * (t - a) := by rw [hc]
  have hp := mul_pos hn hd
  rw [he] at hp
  change 0 < n - c * (t - a)
  linarith

end DifferentialGeometry.PDE.RicciFlow
