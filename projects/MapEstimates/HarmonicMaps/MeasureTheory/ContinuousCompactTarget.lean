/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Topology.TietzeExtension
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Continuous functions of an embedded compact target

A bounded Tietze extension gives Lp integrability of a continuous scalar
function composed with a map into a compact target. Only the actual embedded
map needs an a.e. strongly measurable representative.
-/

noncomputable section
open Filter Function MeasureTheory Set
open scoped ENNReal BoundedContinuousFunction

namespace MeasureTheory

/-- A continuous scalar function on an actually embedded compact target
composes into every finite-measure Lp space when the embedded map is a.e.
strongly measurable. A bounded Tietze extension is constructed, not supplied. -/
theorem memLp_comp_continuous_of_compact_isClosedEmbedding
    {α K V : Type*} [MeasurableSpace α] [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace V] [NormalSpace V] {μ : Measure α} [IsFiniteMeasure μ]
    {e : K → V} (he : _root_.Topology.IsClosedEmbedding e)
    {v : α → K} (hv : AEStronglyMeasurable (fun x => e (v x)) μ)
    {f : K → ℝ} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp (fun x => f (v x)) p μ := by
  let fB : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
  obtain ⟨T, _hTnorm, hTeq⟩ :=
    fB.exists_extension_norm_eq_of_isClosedEmbedding he
  have hval (q : K) : T (e q) = f q := congrFun hTeq q
  have hm : MemLp (fun x => T (e (v x))) p μ :=
    MemLp.of_bound (T.continuous.comp_aestronglyMeasurable hv) ‖T‖
      (Eventually.of_forall fun x => T.norm_coe_le_norm (e (v x)))
  simpa only [hval] using hm

end MeasureTheory

end
