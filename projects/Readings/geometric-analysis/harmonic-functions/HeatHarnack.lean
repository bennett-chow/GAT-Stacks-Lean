/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Parabolic.Harnack.LiYauHarnack
import DifferentialGeometry.Analysis.Parabolic.Harnack.HamiltonDifferentialHarnack

/-!
# Cooling at a fixed point

Drop the nonnegative squared relative slope in Li–Yau. Smoothness and strict
positivity are imposed on the carrier, including the initial slice.
-/

open Bundle Manifold Set DifferentialGeometry
open scoped ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.Harnack

namespace RicciFlow.Heat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)] [NeZero (Module.finrank ℝ E)]

/-- On a closed manifold with nonnegative Ricci curvature a positive heat
solution cools at relative rate at most n / (2t) at every fixed point. -/
theorem cooling_rate_lower_bound
    (g : SmoothRiemannianMetric I M)
    (hRic : ∀ x v, 0 ≤ ricciTensor (I := I) g x v v)
    (D : RealTimeInterval) (u : ℝ → M → ℝ)
    (hu : IsHeatOnStationary D g u)
    (huClosed : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.carrier ×ˢ univ))
    (hpos : ∀ t : ℝ, t ∈ D.carrier → ∀ x : M, 0 < u t x)
    {t : ℝ} (ht : t ∈ D.regular) (ht0 : 0 < t)
    (hcarrier : Icc 0 t ⊆ D.carrier) (hregular : Ioo 0 t ⊆ D.regular)
    (x : M) :
    -(Module.finrank ℝ E : ℝ) / (2 * t) * u t x ≤ deriv (fun s => u s x) t := by
  have h := heat_solution_differential_harnack_of_nonnegative_ricci_on
    g hRic D u hu huClosed hpos ht ht0 hcarrier hregular x
  have htx := hpos t (hcarrier ⟨ht0.le, le_rfl⟩) x
  apply (le_div_iff₀ htx).mp
  exact h.trans (sub_le_self _ (div_nonneg (metric_inner_nonneg g x _) (sq_nonneg _)))

end RicciFlow.Heat

#check @heat_solution_differential_harnack_of_nonnegative_ricci_on
#print axioms heat_solution_differential_harnack_of_nonnegative_ricci_on

#check @heat_solution_harnack_of_nonnegative_ricci_on
#print axioms heat_solution_harnack_of_nonnegative_ricci_on

#check @heat_solution_hamilton_differential_harnack_of_ricci_lower_bound_on
#print axioms heat_solution_hamilton_differential_harnack_of_ricci_lower_bound_on

#check @RicciFlow.Heat.cooling_rate_lower_bound
#print axioms RicciFlow.Heat.cooling_rate_lower_bound
