/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.LimitMapVagueConvergence
import RicciFlow.Bamler.MetricFlow.Lemma923MapSliceExamples
import RicciFlow.Bamler.MetricFlow.TangentFlowLimitExample

/-!
# Non-vacuity of the vague convergence on `M'` at a time of `Q`

Examples for `LimitMapVagueConvergence` (Bamler, *Compactness theory of the space of super Ricci
flows*, Inventiones 2023, proof of Lemma 9.23; L6c step S2, the `hconv` input of the density
identity behind Claim 9.23.4(a) and the conjugate half of Claim 9.23.8), on the `0`-dimensional
realization `pointRealization` of `Lemma923MapRealizationExamples` and its limit maps
(`pointRealization_exists_limitMap`, `Lemma923MapSliceExamples`).

- `pointRealization_tendsto_integral_comap`: at a time `w ∈ Q`, along `ψ = id` and for all stage
  measures `ν_n` and every `ν'`, every hypothesis of the probe form
  `LimitMap.tendsto_integral_comap_of_tendsto_wassersteinOnePrimal` is discharged (the limit map
  `φ_{∞,w}` of Claim 9.23.3 is an open embedding into a point, the slice maps are measurable
  embeddings of a point, and the embedded measures are at `W₁` distance `0`), so the pull-backs to
  `M'` converge vaguely. The `W₁` step reuses
  `MetricFlowPair.wassersteinOnePrimal_eq_zero_of_subsingleton` (`TangentFlowLimitExample`).

In dimension `0` all slices are points, so this shows that the hypotheses are jointly satisfiable
for a genuine `LimitMap`; it does not exercise the chart geometry or the cutoff construction.
-/

open Set Filter MeasureTheory Topology
open MeasureTheory.ProbabilityMeasure
open DifferentialGeometry
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- The slices of the one-point pair are points. -/
private theorem pointPair_slice_subsingleton (t : pointPair.times) :
    Subsingleton (pointPair.flow.Slice t) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The ambient slices of the one-point correspondence are points. -/
private theorem pointCorrespondence_space_subsingleton (t : pointPair.times) :
    Subsingleton (pointCorrespondence.Space t) :=
  inferInstanceAs (Subsingleton PUnit)

attribute [local instance] pointPair_slice_subsingleton

/-- **L6c step S2 for `pointRealization`** (the `hconv` input of the density identity behind
Claim 9.23.4(a) and the conjugate half of Claim 9.23.8, in dimension `0`): there are limit maps
(Claim 9.23.3) and a time `w ∈ Q` at which, along `ψ = id` and for all stage measures `ν_n` and
every `ν'`, every hypothesis of `LimitMap.tendsto_integral_comap_of_tendsto_wassersteinOnePrimal`
holds: `φ_{∞,w}` is an open embedding into a point, the slice maps are measurable embeddings of a
point, and the embedded measures are at `W₁` distance `0` in `Z_w`. Hence the pull-backs to `M'`
converge vaguely. -/
theorem pointRealization_tendsto_integral_comap :
    ∃ Φ : LimitMap pointRealization, ∃ (w : ℝ) (hwQ : w ∈ Φ.Q),
      ∀ (ν : ℕ → ProbabilityMeasure (pointPair.flow.Slice ⟨w, mem_univ w⟩))
        (ν' : ProbabilityMeasure (pointPair.flow.Slice ⟨w, mem_univ w⟩))
        (f : pointRealization.spaceOpens → ℝ), Continuous f → HasCompactSupport f → 0 ≤ f →
        Tendsto (fun n => ∫ p, f p ∂((ν n : Measure _).comap
            fun p : pointRealization.spaceOpens =>
              pointRealization.slice (Φ.d n) (Φ.good w hwQ).1 p.1)) atTop
          (𝓝 (∫ p, f p ∂((ν' : Measure _).comap
            fun p : pointRealization.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩))) := by
  obtain ⟨Φ, -, ⟨w, hwQ⟩, -⟩ := pointRealization_exists_limitMap
  refine ⟨Φ, w, hwQ, fun ν ν' => ?_⟩
  refine Φ.tendsto_integral_comap_of_tendsto_wassersteinOnePrimal hwQ
    ⟨Φ.isEmbedding w hwQ, isOpen_discrete _⟩ strictMono_id (fun _ => mem_univ w)
    (fun _ => ⟨Function.injective_of_subsingleton _, Subsingleton.measurable,
      fun _ _ => Subsingleton.measurableSet⟩) ν ν' ?_
  simp only [MetricFlowPair.wassersteinOnePrimal_eq_zero_of_subsingleton
    (pointCorrespondence_space_subsingleton _)]
  exact tendsto_const_nhds

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end
