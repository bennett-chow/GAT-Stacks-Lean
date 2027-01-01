/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentGaussianHeat
import RicciFlow.VolumeDichotomy.TangentProductConcentration

/-! Concentration of an actual factor from a genuine Gaussian split realization.
The real Gaussian coordinate may live in a smaller universe than either flow.
Only existing ambient kernels are used; no product metric flow is postulated. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
universe u v
namespace RicciFlow.VolumeDichotomy

/-- An actual Gaussian split realization transfers the ambient H bound to the
factor, with no universe restriction and no product evolution constructor. -/
theorem factor_isHConcentrated_of_gaussian_split_realization
    {I : Set ℝ} (F : Bamler.MetricFlow.{u} I) (P : Bamler.MetricFlow.{v} I)
    {H : ℝ≥0} (hP : P.IsHConcentrated H)
    (ι : ∀ t : I, WithLp 2 (F.Slice t × ℝ) → P.Slice t)
    (hι : ∀ t, Isometry (ι t))
    (hkernel : ∀ s t (hst : s ≤ t) (x : F.Slice t) (z : ℝ),
      (tangentProductProbability (F.kernelProbability s t hst x)
        (tangentGaussianProbability z (2 * Real.toNNReal ((t : ℝ) - s))) :
        Measure (WithLp 2 (F.Slice s × ℝ))).map (ι s) =
          P.kernel s t hst (ι t (WithLp.toLp 2 (x,z)))) :
    F.IsHConcentrated H := by
  intro s t hst x y
  have hb := hP s t hst (ι t (WithLp.toLp 2 (x,0))) (ι t (WithLp.toLp 2 (y,0)))
  rw [← hkernel s t hst x 0, ← hkernel s t hst y 0,
    metricVariance_map_isometry _ _ (hι s), (hι t).edist_eq,
    tangentProduct_edist_same_second] at hb
  change metricVariance
    (((F.kernelProbability s t hst x : Measure (F.Slice s)).prod
      (tangentGaussianProbability 0 (2 * Real.toNNReal ((t : ℝ) - s)) : Measure ℝ)).map
        (MeasurableEquiv.toLp 2 (F.Slice s × ℝ)))
    (((F.kernelProbability s t hst y : Measure (F.Slice s)).prod
      (tangentGaussianProbability 0 (2 * Real.toNNReal ((t : ℝ) - s)) : Measure ℝ)).map
        (MeasurableEquiv.toLp 2 (F.Slice s × ℝ))) ≤ _ at hb
  rw [metricVariance_prod_withLp] at hb
  exact (le_add_of_nonneg_right bot_le).trans hb

end RicciFlow.VolumeDichotomy
