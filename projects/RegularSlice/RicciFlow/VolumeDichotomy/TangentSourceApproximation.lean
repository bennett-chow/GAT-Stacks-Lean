/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentGoodTime

/-! Actual paired source/tangent rescalings at a prescribed pole. The source
poles and the rescaling subsequence are constructed by native journal6.24;
the rows retain their original kernels and support inclusions. -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- The genuine rescaled based source rows, with the prescribed tangent at
infinity. These are the native ambient-past pairs, including their actual
strict-past supports. -/
abbrev pairedTangentSourceFamily
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o))
    {t : ℝ} (ht : ∀ o, t ∈ (P o).times)
    (xs : ∀ o, (P o).flow.Slice ⟨t, ht o⟩)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)]
    (κ : ℕ → ℕ) :=
  rescaledPairFamily (fun n => (P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n)))
    t Q (fun n => scale (κ n))

/-- Native data of an actual tangent simultaneously realized by source
rescalings at actual source poles converging to the prescribed limit pole. -/
structure PairedTangentSourceApproximation
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    {t : ℝ} (ht : ∀ o, t ∈ (P o).times) (z : (P none).flow.Slice ⟨t, ht none⟩)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)] where
  poles : ∀ o, (P o).flow.Slice ⟨t, ht o⟩
  pole_eq : poles none = z
  poles_converge : C.PointConvergesWithinIn (fun o => ⟨t, ht o⟩) poles J (I none ∩ Iio t)
  index : ℕ → ℕ
  index_tendsto : Tendsto index atTop atTop
  comparison : Correspondence.{u, u}
    (fun o => (pairedTangentSourceFamily P ht poles Q scale index o).flow) (Iic 0)
  complete : ∀ s, CompleteSpace (comparison.Space s)
  separable : ∀ s, TopologicalSpace.SeparableSpace (comparison.Space s)
  limit_times : comparison.times none = Q.times
  converges : ConvergesWithinOnCompacts
    (pairedTangentSourceFamily P ht poles Q scale index) comparison ∅

/-- Construct the paired rescalings from genuine native pointed convergence
and a true tangent at an arbitrary prescribed limit pole. No source poles or
rescaled-source convergence are supplied as assumptions. -/
theorem exists_pairedTangentSourceApproximation
    {I : Option ℕ → Set ℝ} {A J : Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H) {t : ℝ} (ht : ∀ o, t ∈ (P o).times)
    (z : (P none).flow.Slice ⟨t, ht none⟩) (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)]
    (hQ : (P none).flow.IsTangentFlowAlong ⟨t, ht none⟩ z Q scale) :
    Nonempty (PairedTangentSourceApproximation (J := J) P C ht z Q scale) := by
  obtain ⟨xs, hxs, hpt, κ, hκ, D, hDc, hDs, hDt, hn⟩ :=
    h.exists_convergesWithinOnCompacts_tangentFlow_of_flow hI hH ht hQ
  exact ⟨⟨xs, hxs, hpt, κ, hκ, D, hDc, hDs, hDt, hn⟩⟩

namespace PairedTangentSourceApproximation
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {t : ℝ}
  {ht : ∀ o, t ∈ (P o).times} {z : (P none).flow.Slice ⟨t, ht none⟩}
  {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [∀ n, NeZero (scale n)]
  (D : PairedTangentSourceApproximation (J := J) P C ht z Q scale)

/-- The original length scales of the actual paired rescalings. -/
def lengthScale (n : ℕ) : ℝ := (scale (D.index n) : ℝ)⁻¹

/-- These are positive scales, with exactly the inverse native metric scale. -/
theorem lengthScale_pos (n : ℕ) : 0 < D.lengthScale n :=
  inv_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne _)))

/-- True tangent blowups have original length scales tending to zero. -/
theorem lengthScale_tendsto_zero
    (hs : Tendsto (fun n => (scale n : ℝ)) atTop atTop) :
    Tendsto D.lengthScale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (hs.comp D.index_tendsto)

/-- One genuine retained negative tangent time avoids all old bad source
slices after their source-dependent actual parabolic clocks. -/
theorem exists_retained_good_time
    (good : ℕ → Set ℝ) (hg : ∀ n, volume (I (some n) \ good n) = 0)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ s : ℝ, s ∈ Ioo a b ∧ s < 0 ∧
      (∀ n, s ∈ parabolicTimes (I (some n) ∩ Iic t) (scale (D.index n))
          (-((scale (D.index n) : ℝ)^2 * t)) →
        (s - (-((scale (D.index n) : ℝ)^2 * t))) / (scale (D.index n) : ℝ)^2 ∈ good n) ∧
      ConvergesWithinOnCompacts
        (fun o => pairedTangentSourceFamily P ht D.poles Q scale D.index (o.map σ))
        (D.comparison.reindex (Option.map σ)) {s} := by
  apply exists_negative_retained_parabolic_good_time
    (pairedTangentSourceFamily P ht D.poles Q scale D.index) D.comparison
    ordConnected_Iic D.converges (fun n => I (some n) ∩ Iic t) good
    (fun n => scale (D.index n)) (fun n => -((scale (D.index n) : ℝ)^2 * t))
    (fun n => measure_mono_null
      (show (I (some n) ∩ Iic t) \ good n ⊆ I (some n) \ good n from
        fun _ h => ⟨h.1.1, h.2⟩) (hg n)) hab hb
    (fun _ h => h.2.le.trans hb)

end PairedTangentSourceApproximation
end RicciFlow.VolumeDichotomy
