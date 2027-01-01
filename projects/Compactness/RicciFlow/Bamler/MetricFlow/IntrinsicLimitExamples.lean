/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.IntrinsicLimitConcentration
import RicciFlow.Bamler.MetricFlow.IntrinsicExamples
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactnessExamples
import RicciFlow.Bamler.MetricFlow.EuclideanFlowTangentLimitExample

/-!
# Journal Theorem 8.3 on a constant Euclidean sequence

A consumer of `MetricFlowPair.ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic` (journal
Theorem 8.3) in which every hypothesis holds with genuine Gaussian slices, including the moment
hypothesis `hmom` of the first form `ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_hmom`.
The pair is the Euclidean flow on `ℝⁿ` over `[-1, 0]` with the conjugate heat kernel
`N(0, 2(1 - s) I)` of the origin at time `1` (`MetricFlowPair.EuclideanTangentLimit.gaussPair`).
Its constant sequence
converges to it in the trivial correspondence on compact time-intervals
(`MetricFlowPair.convergesWithinOnCompacts_const`); all flows are `4n`-concentrated (journal
Example 3.48), the sources are intrinsic, and the limit probabilities have finite variance, hence
finite first moment, at every time. The same sequence also exercises the variant with
concentration of the limit derived
(`ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable`), whose separable-ambient
hypothesis holds since the trivial ambient slices are `ℝⁿ`.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace Bamler.MetricFlowPair.EuclideanTangentLimit

open MetricFlow

/-- The Gaussian limit probabilities have finite first moment at every time. -/
theorem gaussPair_exists_wassersteinOnePrimal_ne_top (n : ℕ) (t : (gaussPair n none).times) :
    ∃ x₀ : (gaussPair n none).flow.Slice t,
      wassersteinOnePrimal ((gaussPair n none).conjugate.probability t)
        (Measure.dirac x₀).toProbabilityMeasure ≠ ∞ := by
  refine exists_wassersteinOnePrimal_dirac_ne_top_of_metricVariance_ne_top _ ?_
  change metricVariance
    (gaussianHeatMeasure (E := EuclideanSpace ℝ (Fin n)) (Real.toNNReal (1 - t)) 0)
    (gaussianHeatMeasure (E := EuclideanSpace ℝ (Fin n)) (Real.toNNReal (1 - t)) 0) ≠ ∞
  rw [metricVariance_gaussianHeatMeasure, edist_self, zero_pow two_ne_zero, zero_add]
  exact ENNReal.ofReal_ne_top

/-- **Journal Theorem 8.3 on the constant sequence of a Gaussian pair.** Every hypothesis of
the first form `ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_hmom` (that of the printed
theorem `ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic`, and `hmom`) holds for the constant
sequence of the
Euclidean pair `gaussPair n none` in its trivial correspondence: the limit domain `[-1, 0]` is an
interval, the pairs converge on compact time-intervals, all flows are `4n`-concentrated, the
sources are almost always intrinsic, and the limit probabilities have finite first moment at
every time. The theorem then gives that the limit flow is almost always intrinsic. -/
theorem gaussPair_const_isAlmostAlwaysIntrinsic (n : ℕ) :
    (Icc (-1 : ℝ) 0).OrdConnected ∧
      ConvergesWithinOnCompacts (fun _ : Option ℕ => gaussPair n none)
        ((Correspondence.constant (gaussPair n none).flow Unit).reindex fun _ : Option ℕ => ())
        (gaussPair n none).times ∧
      (gaussPair n none).flow.IsHConcentrated (4 * n) ∧
      (gaussPair n none).flow.IsAlmostAlwaysIntrinsic ∧
      volume (Subtype.val '' {t : (gaussPair n none).times |
        ∀ x₀ : (gaussPair n none).flow.Slice t,
          wassersteinOnePrimal ((gaussPair n none).conjugate.probability t)
            (Measure.dirac x₀).toProbabilityMeasure = ∞}) = 0 ∧
      (gaussPair n none).flow.IsAlmostAlwaysIntrinsic := by
  have hI : (Icc (-1 : ℝ) 0).OrdConnected := ordConnected_Icc
  have hconv := convergesWithinOnCompacts_const (gaussPair n none)
  have hH := gaussPair_isHConcentrated n none
  have hint : (gaussPair n none).flow.IsAlmostAlwaysIntrinsic :=
    (euclideanFlow_isIntrinsic n _).isAlmostAlwaysIntrinsic
  have hmom : volume (Subtype.val '' {t : (gaussPair n none).times |
      ∀ x₀ : (gaussPair n none).flow.Slice t,
        wassersteinOnePrimal ((gaussPair n none).conjugate.probability t)
          (Measure.dirac x₀).toProbabilityMeasure = ∞}) = 0 := by
    have hempty : {t : (gaussPair n none).times | ∀ x₀ : (gaussPair n none).flow.Slice t,
        wassersteinOnePrimal ((gaussPair n none).conjugate.probability t)
          (Measure.dirac x₀).toProbabilityMeasure = ∞} = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht => ?_
      obtain ⟨x₀, hx₀⟩ := gaussPair_exists_wassersteinOnePrimal_ne_top n t
      exact hx₀ (ht x₀)
    rw [hempty, image_empty, measure_empty]
  exact ⟨hI, hconv, hH, hint, hmom, hconv.isAlmostAlwaysIntrinsic hI (fun _ => hH)
    (fun _ => hint)⟩

/-- **Journal Theorem 8.3 with concentration of the limit derived, on the constant Gaussian
sequence.** Only the source flows are assumed `4n`-concentrated; the ambient slices of the trivial
correspondence are separable. -/
theorem gaussPair_const_isAlmostAlwaysIntrinsic_of_separable (n : ℕ) :
    (gaussPair n none).flow.IsAlmostAlwaysIntrinsic := by
  obtain ⟨hI, hconv, hH, hint, -, -⟩ := gaussPair_const_isAlmostAlwaysIntrinsic n
  have : ∀ t, SeparableSpace
      (((Correspondence.constant (gaussPair n none).flow Unit).reindex
        fun _ : Option ℕ => ()).Space t) :=
    fun t => inferInstanceAs (SeparableSpace ((gaussPair n none).flow.Slice t))
  exact hconv.isAlmostAlwaysIntrinsic_of_separable hI (fun _ => hH) (fun _ => hint)

end Bamler.MetricFlowPair.EuclideanTangentLimit
