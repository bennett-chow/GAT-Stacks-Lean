/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalTangentSequence
import RicciFlow.Bamler.MetricFlow.ConjugateVarianceBoundary

/-! # Distinguished variance of a rescaled pointed past

The terminal pole is omitted from the strict past. Its concentration bound
still controls the variance of every distinguished probability before time zero.
-/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Pointed rescalings preserve the upper bound H times the depth. -/
theorem IsHConcentrated.rescaledPointed_variance_le {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (t : I) (p : F.Slice t) (l : ℝ≥0) [NeZero l]
    (v : (F.rescaledPointedPair t p l).times) :
    (F.rescaledPointedPair t p l).conjugate.variance v ≤ ENNReal.ofReal ((H : ℝ) * -(v : ℝ)) := by
  let P := F.pointedPastPair t p
  let b := -((l : ℝ)^2 * (t : ℝ))
  let s : P.times := parabolicPreTime (c := l) (t₀ := b) v
  let θ : I := ⟨s, s.2.1⟩
  let e := P.flow.parabolicRescaleEquiv l b v
  have hrow := F.map_pointedPastPair_probability t p s
  have hv := hF θ t s.2.2.le p p
  rw [edist_self, zero_pow (by decide : 2 ≠ 0), zero_add] at hv
  have hprob : P.conjugate.variance s ≤ ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ))) := by
    unfold ConjugateHeatFlow.variance
    have hi := metricVariance_map_isometry ((P.conjugate.probability s).toMeasure)
      ((P.conjugate.probability s).toMeasure) (F.isometry_pointedPastPair_slice t p s)
    rw [← hi]
    change metricVariance ((P.conjugate.probability s).toMeasure.map Subtype.val)
      ((P.conjugate.probability s).toMeasure.map Subtype.val) ≤ _
    rw [hrow]
    exact hv
  let := (P.flow.parabolicRescale l b).measurableSpace v
  let := (P.flow.parabolicRescale l b).metric v
  let := (P.flow.parabolicRescale l b).borelSpace v
  let := (P.flow.parabolicRescale l b).separable v
  have hscaled : (F.rescaledPointedPair t p l).conjugate.variance v =
      (l : ℝ≥0∞)^2 * P.conjugate.variance s := by
    change metricVariance (((P.conjugate.probability s).map e).toMeasure)
      (((P.conjugate.probability s).map e).toMeasure) = _
    rw [ProbabilityMeasure.toMeasure_map]
    exact metricVariance_map_of_edist_eq _ _ e.measurable (P.flow.edist_parabolicRescaleEquiv l b v)
  have htime : (l : ℝ)^2 * ((H : ℝ) * ((t : ℝ) - (s : ℝ))) = (H : ℝ) * -(v : ℝ) := by
    change (l : ℝ)^2 * ((H : ℝ) * ((t : ℝ) - ((v : ℝ) - -((l : ℝ)^2 * (t : ℝ))) /
      (l : ℝ)^2)) = _
    have hl : (l : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne _)
    field_simp
    ring
  rw [hscaled, ← htime, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow l.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_right hprob _

/-- At a singleton time the backward row of its unique point is the
distinguished probability of any conjugate heat flow. -/
theorem ConjugateHeatFlow.kernel_eq_probability_of_subsingleton (μ : F.ConjugateHeatFlow)
    (s t : I) (hst : s ≤ t) [Subsingleton (F.Slice t)] (x : F.Slice t) :
    F.kernel s t hst x = (μ.probability s).toMeasure := by
  have ht : (μ.probability t).toMeasure = Measure.dirac x := by
    ext A hA
    by_cases hx : x ∈ A
    · have h : A = univ := eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
      simp [h]
    · have h : A = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
        hx ((Subsingleton.elim y x) ▸ hy)
      simp [h]
  rw [μ.reproduction s t hst, ht]
  exact (Measure.dirac_bind (F.kernel s t hst).measurable x).symm

end Bamler.MetricFlow
