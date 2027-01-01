/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.InteriorTangentSlices
import RicciFlow.VolumeDichotomy.CMZRetainedConcentration
import RicciFlow.Bamler.MetricFlow.SupportConcentration

/-! # Concentration of the actual CMZ source family

The selected original limit supplies concentration. Support restriction,
translation and the native parabolic rescaling preserve its constant. The
given tangent then has a concentrated conull time restriction retaining the
selected negative time. No all-times concentration of the tangent or of an
arbitrary closed presentation is inferred.
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Every actual based rescaling retains the concentration constant of the
original full metric flow, including its genuine support restriction. -/
theorem standardTangentFamily_source_isHConcentrated
    (G : MetricFlow.{u} (Iic (0 : ℝ))) (z : G.Slice ⟨0, by simp⟩)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)]
    {H : ℝ≥0} (hG : G.IsHConcentrated H) (n : ℕ) :
    (standardTangentFamily G z T scale (some n)).flow.IsHConcentrated H := by
  have hp : (G.pointedPastPair ⟨0, by simp⟩ z).flow.IsHConcentrated H :=
    hG.supportFlow.restrict _ inter_subset_left
  exact ((G.pointedPastPair ⟨0, by simp⟩ z).flow.isHConcentrated_parabolicRescale_iff
    (scale n) (-((scale n : ℝ)^2 * 0)) H).mpr hp

/-- Concentration of the original strict past is enough for every actual
interior tangent source; neither tangency nor source regularity is needed. -/
theorem interiorTangentSourceFamily_source_isHConcentrated
    {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h) (hb : b < h)
    (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)]
    (κ : ℕ → ℕ) {H : ℝ≥0} (hQ : (closedLimitStrictPast Q full).IsHConcentrated H) (n : ℕ) :
    (interiorTangentSourceFamily Q full hb z T scale κ (some n)).flow.IsHConcentrated H :=
  standardTangentFamily_source_isHConcentrated _ z T scale
    (interiorPastFlow_concentrated _ hQ hb) (κ n)

namespace SelectedInteriorTangentSlices
variable {h b : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {full : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
  {T : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [∀ n, NeZero (scale n)]
  (S : SelectedInteriorTangentSlices Q full hb z T scale)

/-- The selected comparison yields concentration on an actual conull domain
of the specified tangent containing the selected time. Its surviving slices,
transition kernels and distinguished probabilities are the original ones. -/
theorem exists_concentrated_tangent_time_domain {H : ℝ≥0}
    (hQ : (closedLimitStrictPast Q full).IsHConcentrated H) :
    ∃ G : Set ℝ, ∃ hG : G ⊆ T.times,
      volume (Iic (0 : ℝ) \ G) = 0 ∧ S.time ∈ G ∧
        (T.flow.restrict hG).IsHConcentrated H := by
  let : ∀ t, SeparableSpace (S.correspondence.Space t) := S.separable
  obtain ⟨G, hG, hnull, hret, hconc⟩ :=
    S.convergence.exists_conull_isHConcentrated_retaining ordConnected_Iic
      (interiorTangentSourceFamily_source_isHConcentrated Q full hb z T scale S.subseq hQ)
  exact ⟨G, hG, hnull, hret ⟨mem_singleton S.time, S.negative.le⟩, hconc⟩

end SelectedInteriorTangentSlices
end RicciFlow.VolumeDichotomy
