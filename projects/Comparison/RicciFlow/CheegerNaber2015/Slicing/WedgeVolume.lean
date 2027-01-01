/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.WedgeMeasure
import RicciFlow.CheegerNaber2015.Slicing.DensityComparison
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingWedgeMean

/-! Equations (4.6)–(4.8) on each measurable subset of controlled relative volume. -/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

universe u

/-- A sufficiently accurate splitting has full-wedge mass between one half
and three halves of the ordinary volume on every measurable inner set of
controlled relative volume. The tolerance is chosen before the map and set. -/
theorem exists_pos_splitting_wedge_mass_comparison (k : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M)
      (u : Fin k → M → ℝ) (p : M) {r ε : ℝ},
      IsComponentSplittingOnBall g u p r ε → ε ≤ τ →
      letI : MeasurableSpace M := borel M
      ∀ (S : Set M), MeasurableSet S → S ⊆ riemannianBallOf g p r →
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g p r) ≤
          D * (riemannianVolumeMeasure I M g).real S →
        ENNReal.ofReal (1 / 2) * riemannianVolumeMeasure I M g S ≤ differentialWedgeMeasure g u S ∧
          differentialWedgeMeasure g u S ≤
            ENNReal.ofReal (3 / 2) * riemannianVolumeMeasure I M g S := by
  obtain ⟨C, hC, herr⟩ := exists_pos_componentSplitting_wedge_error_bound (I := I) k
  let τ := min 1 (1 / (2 * C * D))
  have hD0 := zero_lt_one.trans_le hD
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  refine ⟨τ, hτ, hτ1, ?_⟩
  intro M _ _ _ _ _ g u p r ε h hε
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro S hS hST hvol
  let T := riemannianBallOf g p r
  let μ := riemannianVolumeMeasure I M g
  have hi := herr M g u p h (hε.trans hτ1)
  change Integrable (differentialWedgeNorm g u) μ[|T] ∧
    (∫ x, |differentialWedgeNorm g u x - 1| ∂μ[|T]) ≤ C * ε at hi
  have hlim : ε ≤ 1 / (2 * C * D) := hε.trans (min_le_right _ _)
  have hprod := (le_div_iff₀ (show 0 < 2 * C * D by positivity)).mp hlim
  have hsmall : (C * ε) * μ.real T ≤ μ.real S / 2 := by
    have hv : μ.real T ≤ D * μ.real S := hvol
    have hscale := mul_le_mul_of_nonneg_left hv (mul_nonneg hC.le h.tolerance_pos.le)
    have hx := mul_le_mul_of_nonneg_right hprod (measureReal_nonneg (μ := μ) (s := S))
    nlinarith only [hscale, hx]
  exact withDensity_apply_bounds_of_cond_error hS hST h.mass_ne_zero h.mass_ne_top
    (fun x _ => differentialWedgeNorm_nonneg g u x) hi.1 hi.2 hsmall

end DifferentialGeometry
