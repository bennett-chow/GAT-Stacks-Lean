/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScaleNormalizedStaticScaling

/-! # Transport of literal almost-staticity from a smaller radius to unit radius

For `r ≤ 1`, the literal scalar-mean bound implies the scale-normalized
bound at the same radius, regardless of the sign of that mean. The canonical
rescaling by `r⁻²` then gives the literal condition at unit radius. The exact
scalar-mean law retains the actual rescaled metric and kernel. The general
two-sided scaling equivalence remains the one for the explicitly normalized
predicate in `ScaleNormalizedStaticScaling`.

The literal condition is Bamler III, arXiv:2009.03243v2, `Def_static`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace RicciFlow.Bamler.Structure

/-- At a radius at most one the literal almost-static condition implies
the normalized condition with the same tolerance, pole, radius and time band. -/
theorem IsAlmostStatic.scaleNormalized_of_radius_le_one
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {T ε r : ℝ} {p : M}
    (h : IsAlmostStatic S K T ε r p) (hr : r ≤ 1) :
    IsScaleNormalizedAlmostStatic S K T ε r p := by
  refine ⟨h.epsilon_pos, h.epsilon_lt_one, h.radius_pos, h.time_domain,
    h.ricci_energy, ?_, h.scalar_lower⟩
  intro t ht
  have hrSq : r ^ 2 ≤ 1 := by nlinarith only [h.radius_pos, hr]
  calc
    r ^ 2 * (∫ x, metricScalarAt (S.base.metric t) x
        ∂conjugateKernelMeasure S.base.metric K T p t) ≤ r ^ 2 * ε :=
      mul_le_mul_of_nonneg_left (h.scalar_upper t ht) (sq_nonneg r)
    _ ≤ ε := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hrSq h.epsilon_pos.le

end RicciFlow.Bamler.Structure

namespace RicciFlow.Analysis.Heat.Evolving

/-- The actual scalar mean on the canonical unit rescaling equals `r²`
times the original scalar mean. No nonnegativity of the mean is required. -/
theorem integral_scalar_conjugate_unit_rescaling
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {r : ℝ} (hr : 0 < r) (t₀ T s : ℝ) (p : M) :
    (∫ x, metricScalarAt
        (rescaledMetricFamily g (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) t₀
          ((r⁻¹ ^ 2) * (s - t₀))) x
      ∂conjugateKernelMeasure
        (rescaledMetricFamily g (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) t₀)
        (rescaledKernel (Module.finrank ℝ E) K (r⁻¹ ^ 2) t₀)
        ((r⁻¹ ^ 2) * (T - t₀)) p ((r⁻¹ ^ 2) * (s - t₀))) =
      r ^ 2 * ∫ x, metricScalarAt (g s) x ∂conjugateKernelMeasure g K T p s := by
  simpa only [inv_pow, inv_inv] using integral_scalar_conjugate_rescaled
    g K (pow_pos (inv_pos.mpr hr) 2) t₀ T s p

end RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Bamler.Structure

/-- Literal almost-staticity at `r ≤ 1` transports to literal unit-radius
almost-staticity on the actual canonical parabolic solution and rescaled kernel.
The time origin is arbitrary in the original carrier. -/
theorem IsAlmostStatic.rescaled_unit_of_radius_le_one
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {T ε r : ℝ} {p : M}
    (h : IsAlmostStatic S K T ε r p) (hr : r ≤ 1)
    (t₀ : ℝ) (ht₀ : t₀ ∈ J.carrier) :
    IsAlmostStatic
      (parabolicSolution S t₀ (r⁻¹ ^ 2) (pow_pos (inv_pos.mpr h.radius_pos) 2) ht₀)
      (rescaledKernel (Module.finrank ℝ E) K (r⁻¹ ^ 2) t₀)
      ((r⁻¹ ^ 2) * (T - t₀)) ε 1 p := by
  have hscale : Real.sqrt (r⁻¹ ^ 2) * r = 1 := by
    rw [Real.sqrt_sq (inv_nonneg.mpr h.radius_pos.le), inv_mul_cancel₀ h.radius_pos.ne']
  have hunit := (h.scaleNormalized_of_radius_le_one hr).rescaled
    (pow_pos (inv_pos.mpr h.radius_pos) 2) t₀ ht₀
  rw [hscale] at hunit
  exact (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).mp hunit

end RicciFlow.Bamler.Structure
