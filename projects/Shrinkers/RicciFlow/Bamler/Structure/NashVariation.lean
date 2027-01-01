/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashRicci

/-!
# Two-sided variation at a common entropy reference time

This is the common-reference estimate used in Bamler III
`Prop_inheriting_bounds`. The scalar lower bound is imposed at the original
reference time `s`, as in the proved paper-I comparison. The different
intermediate-time hypothesis printed in III `Prop_NN_variation_bound` is not
silently substituted. Equal-time Dirac transitions at the comparison slice
are included. The target energy is derived from the actual Ricci flow.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The entropy difference is bounded in both directions using the same
comparison-slice Wasserstein distance and the larger of the two pole times. -/
theorem abs_pointedNashEntropy_sub_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t₀ t₁ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt₀ : r ≤ t₀) (hrt₁ : r ≤ t₁)
    (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (hn : 0 < Module.finrank ℝ E)
    (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (x₀ x₁ : M) :
    letI := (S.family.metric r).toPseudoMetricSpace
    |pointedNashEntropy S.family.metric K s t₀ x₀ -
      pointedNashEntropy S.family.metric K s t₁ x₁| ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
        (ProbabilityMeasure.wassersteinOne
          (conjugateKernelProbability S.family.metric K hK
            (has.trans hsr.le) hrt₀ ht₀b x₀)
          (conjugateKernelProbability S.family.metric K hK
            (has.trans hsr.le) hrt₁ ht₁b x₁)).toReal +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log ((max t₀ t₁ - s) / (r - s)) := by
  let := (S.family.metric r).toPseudoMetricSpace
  have h01 := pointedNashEntropy_comparison S hS hK hg hflow hcarrier
    has hsr hrt₀ hrt₁ ht₀b ht₁b hn Rmin hR x₀ x₁
  have h10 := pointedNashEntropy_comparison S hS hK hg hflow hcarrier
    has hsr hrt₁ hrt₀ ht₁b ht₀b hn Rmin hR x₁ x₀
  have hlog₀ : Real.log ((t₀ - s) / (r - s)) ≤
      Real.log ((max t₀ t₁ - s) / (r - s)) := by
    apply Real.log_le_log (div_pos (sub_pos.mpr (hsr.trans_le hrt₀)) (sub_pos.mpr hsr))
    exact div_le_div_of_nonneg_right (sub_le_sub_right (le_max_left _ _) _) (sub_pos.mpr hsr).le
  have hlog₁ : Real.log ((t₁ - s) / (r - s)) ≤
      Real.log ((max t₀ t₁ - s) / (r - s)) := by
    apply Real.log_le_log (div_pos (sub_pos.mpr (hsr.trans_le hrt₁)) (sub_pos.mpr hsr))
    exact div_le_div_of_nonneg_right (sub_le_sub_right (le_max_right _ _) _) (sub_pos.mpr hsr).le
  have hn0 : 0 ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
  rw [ProbabilityMeasure.wassersteinOne_comm] at h10
  apply abs_le.mpr
  constructor
  · have hh := h10.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog₀ hn0))
    linarith only [hh]
  · exact h01.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog₁ hn0))

end RicciFlow.Bamler.Structure
