/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Basic

/-!
# Anchored first moments under transport

The Dirac distance identity and the dual triangle inequality transfer an
extended anchored first moment. A finite transport bound and one finite
first moment produce both the other integrability domain and its real bound.
No boundedness, completeness or compactness is required.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace MeasureTheory.ProbabilityMeasure
/-- Transport transfers the anchored extended first moment without a finiteness assumption. -/
theorem lintegral_edist_le_add_wassersteinOne
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ ν : ProbabilityMeasure X) (o : X) :
    (∫⁻ x, edist o x ∂(ν : Measure X)) ≤
      (∫⁻ x, edist o x ∂(μ : Measure X)) + wassersteinOne μ ν := by
  simpa only [wassersteinOne_dirac] using
    wassersteinOne_triangle (Measure.dirac o).toProbabilityMeasure μ ν

/-- Finite transport and one actual first moment produce the other first moment and its bound. -/
theorem integrable_dist_and_integral_le_of_wassersteinOne_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : ProbabilityMeasure X) (o : X) {S : ℝ} (hS : 0 ≤ S)
    (hμ : Integrable (fun x => dist o x) (μ : Measure X))
    (hW : wassersteinOne μ ν ≤ ENNReal.ofReal S) :
    Integrable (fun x => dist o x) (ν : Measure X) ∧
      (∫ x, dist o x ∂(ν : Measure X)) ≤ (∫ x, dist o x ∂(μ : Measure X)) + S := by
  have heμ : (∫⁻ x, edist o x ∂(μ : Measure X)) =
      ENNReal.ofReal (∫ x, dist o x ∂(μ : Measure X)) := by
    simpa only [edist_dist] using
      (ofReal_integral_eq_lintegral_ofReal hμ
        (Eventually.of_forall fun x => dist_nonneg)).symm
  have h0 : 0 ≤ ∫ x, dist o x ∂(μ : Measure X) :=
    integral_nonneg fun x => dist_nonneg
  have hb := (lintegral_edist_le_add_wassersteinOne μ ν o).trans
    (add_le_add (le_refl _) hW)
  rw [heμ, ← ENNReal.ofReal_add h0 hS] at hb
  have hν : Integrable (fun x => dist o x) (ν : Measure X) := by
    refine ⟨(continuous_const.dist continuous_id).measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => dist_nonneg)]
    simpa only [edist_dist] using hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hν, ?_⟩
  have heν := ofReal_integral_eq_lintegral_ofReal hν
    (Eventually.of_forall fun x => dist_nonneg)
  simp only [edist_dist, ← heν] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg h0 hS)).mp hb
end MeasureTheory.ProbabilityMeasure
