/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.LimitMapDensityIdentity
import RicciFlow.Bamler.MetricFlow.Lemma923MapSliceExamples
import RicciFlow.Bamler.MetricFlow.TangentFlowLimitExample

/-!
# Non-vacuity of the density identity at a time of `Q`

Examples for `LimitMapDensityIdentity` (Bamler, *Compactness theory of the space of super Ricci
flows*, Inventiones 2023, proof of Lemma 9.23, the fourth claim environment of that proof, Claim
9.23.4(a), at a time of `Q`; L6c step S3), on the `0`-dimensional realization `pointRealization`
of `Lemma923MapRealizationExamples` and its limit maps (`pointRealization_exists_limitMap`).

- `pointRealization_comap_map_eq_withDensity`: at a time `w ∈ Q`, along `ψ = id`, with the
  constant stage densities `u = κ⁻¹` (`κ` the volume of the point), the slab `(-1, 1)` and the
  constant limit `v = κ⁻¹`, every hypothesis of the probe form `LimitMap.comap_map_eq_withDensity`
  is discharged for all stage measures `ν_n` and every `ν'`: the limit map is an open embedding
  into a point, the slices are measurable embeddings of a point, the stage identities hold because
  every probability measure on a point pulls back to `κ⁻¹ dvol`, and the embedded measures are at
  `W₁` distance `0`. The conclusion is `φ_{∞,w}^* ν' = κ⁻¹ dg'_w` on `M'`.

In dimension `0` all slices are points, so this shows that the hypotheses are jointly satisfiable
for a genuine `LimitMap`, including the stage identities; it does not exercise the chart geometry.
-/

open Set Filter MeasureTheory Topology
open MeasureTheory.ProbabilityMeasure
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

/-- `ℝ⁰`. -/
local notation "ℝ⁰" => EuclideanSpace ℝ (Fin 0)

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

/-- The slices of the one-point pair are points. -/
private theorem slice_subsingleton_pointPair (t : pointPair.times) :
    Subsingleton (pointPair.flow.Slice t) :=
  inferInstanceAs (Subsingleton PUnit)

attribute [local instance] slice_subsingleton_pointPair

/-- **Every probability measure on a point pulls back to `κ⁻¹ dvol`** on the limit domain of
`pointLimit`, `κ` the volume of the point. -/
private theorem comap_eq_withDensity_inv_of_subsingleton {Y : Type*} [MeasurableSpace Y]
    [Subsingleton Y] (μ : ProbabilityMeasure Y) (ι : pointLimit.domain → Y) {κ : ℝ}
    (hκ : 0 < κ) (hvol : riemannianVolumeMeasure 𝓘(ℝ, ℝ⁰) pointLimit.domain
      (pointLimit.pullback 0 0) univ = ENNReal.ofReal κ) :
    (μ : Measure Y).comap ι =
      (riemannianVolumeMeasure 𝓘(ℝ, ℝ⁰) pointLimit.domain (pointLimit.pullback 0 0)).withDensity
        fun _ => ENNReal.ofReal κ⁻¹ := by
  ext S _
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · rw [measure_empty, measure_empty]
  · have hSu : S = univ := eq_univ_of_forall fun q => Subsingleton.elim p q ▸ hp
    subst hSu
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_const, hvol,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), inv_mul_cancel₀ hκ.ne', ENNReal.ofReal_one,
      Measure.comap_apply _ (Function.injective_of_subsingleton _)
        (fun _ _ => Subsingleton.measurableSet) _ MeasurableSet.univ,
      (eq_univ_of_forall fun z => ⟨p, mem_univ _, Subsingleton.elim _ z⟩ : ι '' univ = univ),
      measure_univ]

/-- **L6c step S3 for `pointRealization`** (Claim 9.23.4(a) at a time of `Q`, in dimension `0`):
there are limit maps (Claim 9.23.3), a time `w ∈ Q` and `κ > 0` such that, for all stage measures
`ν_n` and every `ν'`, the stage identities `φ_{n,w}^* ν_n = κ⁻¹ dg_n` hold and every other
hypothesis of the probe form `LimitMap.comap_map_eq_withDensity` holds along `ψ = id` with the
constant densities `u = v = κ⁻¹` on the slab `(-1, 1)`; hence `φ_{∞,w}^* ν' = κ⁻¹ dg'_w` on
`M'`. -/
theorem pointRealization_comap_map_eq_withDensity :
    ∃ Φ : LimitMap pointRealization, ∃ (w : ℝ) (hwQ : w ∈ Φ.Q) (κ : ℝ), 0 < κ ∧
      ∀ (ν : ℕ → ProbabilityMeasure (pointPair.flow.Slice ⟨w, mem_univ w⟩))
        (ν' : ProbabilityMeasure (pointPair.flow.Slice ⟨w, mem_univ w⟩)),
        (∀ n, (ν n : Measure _).comap (pointRealization.slice (Φ.d n) (Φ.good w hwQ).1) =
          (riemannianVolumeMeasure 𝓘(ℝ, ℝ⁰) pointLimit.domain
            (pointLimit.pullback (Φ.d n) (w - 0))).withDensity fun _ => ENNReal.ofReal κ⁻¹) ∧
        (ν' : Measure _).comap
            (fun p : pointRealization.spaceOpens => Φ.map w hwQ ⟨p.1, p.2⟩) =
          (riemannianVolumeMeasure 𝓘(ℝ, ℝ⁰) pointRealization.spaceOpens
            ((pointRealization.limitMetric w).restrictOpen
              pointRealization.spaceOpens)).withDensity
            fun _ => ENNReal.ofReal κ⁻¹ := by
  obtain ⟨Φ, -, ⟨w, hwQ⟩, -⟩ := pointRealization_exists_limitMap
  obtain ⟨κ, hvol, hκ⟩ : ∃ κ : ℝ, riemannianVolumeMeasure 𝓘(ℝ, ℝ⁰) pointLimit.domain
      (pointLimit.pullback 0 0) univ = ENNReal.ofReal κ ∧ 0 < κ := by
    have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, ℝ⁰))
      (M := pointLimit.domain) (pointLimit.pullback 0 0)
    have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓘(ℝ, ℝ⁰))
      (M := pointLimit.domain) (pointLimit.pullback 0 0)
    have hcpt : IsCompact (univ : Set pointLimit.domain) :=
      Set.subsingleton_of_subsingleton.isCompact
    exact ⟨_, (ENNReal.ofReal_toReal hcpt.measure_lt_top.ne).symm,
      ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _
        ⟨⟨pointLimit.center, pointLimit.center_mem⟩, mem_univ _⟩) hcpt.measure_lt_top.ne⟩
  refine ⟨Φ, w, hwQ, κ, hκ, fun ν ν' => ?_⟩
  have hw : w ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := (Φ.good w hwQ).1
  have hsub : ∀ t, Subsingleton (pointCorrespondence.Space t) := fun _ =>
    inferInstanceAs (Subsingleton PUnit)
  have hν : ∀ n, (ν n : Measure _).comap (pointRealization.slice (Φ.d n) (Φ.good w hwQ).1) =
      (riemannianVolumeMeasure 𝓘(ℝ, ℝ⁰) pointLimit.domain
        (pointLimit.pullback (Φ.d n) (w - 0))).withDensity fun _ => ENNReal.ofReal κ⁻¹ :=
    fun n => comap_eq_withDensity_inv_of_subsingleton (ν n) _ hκ hvol
  refine ⟨hν, Φ.comap_map_eq_withDensity hwQ ⟨Φ.isEmbedding w hwQ, isOpen_discrete _⟩
    (fun _ _ _ => κ⁻¹) strictMono_id (a := -1) (b := 1) (by norm_num) le_rfl
    (show w - 0 ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith [hw.1], by linarith [hw.2]⟩) continuousOn_const
    (fun K _ _ => tendsto_const_nhds.tendstoUniformlyOn_const K) (fun _ => continuous_const)
    (fun _ => mem_univ w)
    (fun _ => ⟨Function.injective_of_subsingleton _, Subsingleton.measurable,
      fun _ _ => Subsingleton.measurableSet⟩) ν
    hν ν' ?_⟩
  simp only [MetricFlowPair.wassersteinOnePrimal_eq_zero_of_subsingleton (hsub _)]
  exact tendsto_const_nhds

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end
