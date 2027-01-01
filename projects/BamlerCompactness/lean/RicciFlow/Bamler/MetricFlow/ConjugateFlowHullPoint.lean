/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateFlowHull
import RicciFlow.Bamler.MetricFlow.PointRepresentation
/-! # Representing points as limits on the compact intervals of the interval domain
Journal Theorem 6.19, with the compact intervals of journal Definitions 6.7 and 6.10 taken in the
interval domain, as for Theorems 6.13 and 6.20 in `ConjugateFlowHullStrict` and
`ConjugateFlowHullKernel`. Let metric flow pairs over an interval limit domain `I none` converge
within a correspondence on compact time-intervals, uniformly over `J`, all flows being
H-concentrated for one `H`. For times `t (some n) → t none` and any point `x` of the limit slice
at `t none`, there are points of the source slices at `t (some n)` converging to `x` within the
correspondence on every compact interval of `I none ∩ Iio (t none)`, not only on the compact
intervals of the conull time set `(P none).times ∩ Iio (t none)`.

The proof is the engine `ConvergesWithinOnWindows.exists_pointConvergesWithinIn` of
`PointRepresentation`, whose diagonal choice runs over an exhaustion of `I none ∩ Iio (t none)`
by compact windows; the same engine gives the literal form
`ConvergesWithinOnCompacts.exists_pointConvergesWithin` and the form under convergence on the
whole limit domain, `ConvergesWithin.exists_pointConvergesWithinIn`.
-/
open Set Function MeasureTheory MeasureTheory.ProbabilityMeasure Filter Metric
open scoped ENNReal NNReal Topology
universe u v
noncomputable section
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {t : Option ℕ → ℝ} {ht : ∀ o, t o ∈ (P o).times}

variable (t ht) in
/-- **Journal Theorem 6.19** on the compact intervals of the interval domain: let metric flow
pairs over an interval limit domain converge within a correspondence on compact time-intervals,
uniformly over `J`, all flows being H-concentrated for one `H`. For times `t (some n)` of the
source flows converging to a time `t none` of the limit flow, every point `x` of the limit slice
at `t none` is the limit within the correspondence, uniformly over `J`, of points of the source
slices at `t (some n)`, on every compact interval of `I none ∩ Iio (t none)`. -/
theorem ConvergesWithinOnCompacts.exists_pointConvergesWithinIn
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected) {H : ℝ≥0}
    (hH : ∀ o, (P o).flow.IsHConcentrated H)
    (htlim : Tendsto (fun n => t (some n)) atTop (𝓝 (t none)))
    (x : (P none).flow.Slice ⟨t none, ht none⟩) :
    ∃ xs : ∀ o, (P o).flow.Slice ⟨t o, ht o⟩, xs none = x ∧
      C.PointConvergesWithinIn (fun o => ⟨t o, ht o⟩) xs J (I none ∩ Iio (t none)) :=
  h.convergesWithinOnWindows.exists_pointConvergesWithinIn t ht (h.hasTimewiseSubsequences hI) hI
    hH htlim x
end Bamler.MetricFlowPair
