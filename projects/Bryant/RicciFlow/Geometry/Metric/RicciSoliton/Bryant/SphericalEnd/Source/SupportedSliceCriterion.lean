/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CommonScaleSliceCriterion
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalLimitSupport

/-! # Testing only supported measured tangents with their actual curvature concentration -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal Topology
universe u
namespace BryantBlueprint.SphericalEnd
variable {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (x : F.Slice t)
  (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))

/-- Restricting a vertex-preserving representative isometry to a finite cost
window does not change the distance to a fixed measured reference. -/
theorem modelWindowDistance_eq_of_aeIsometry {U V : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (e : U.AEIsometry V) (T : ℝ) : modelWindowDistance U Q T = modelWindowDistance V Q T :=
  (e.onCommonWindow (fun _ h => h.2 : Icc (-T) 0 ⊆ Iic 0)
    (fun _ h => h.2 : Icc (-T) 0 ⊆ Iic 0)).fDistance_eq_left (empty_subset _) _

/-- A one-slice test for supported, fully defined tangents yields the same test on
all full concentrated future-continuous representatives. The support isometry is
defined at the vertex and at the exact time minus one. -/
theorem single_slice_detection_of_support {H : ℝ≥0}
    (hs : ∀ (Y : ℕ → MetricFlow.{u} (Iic (0 : ℝ))) (μ : ∀ i, (Y i).ConjugateHeatFlow),
      let U := fun i => ofConjugateHeatFlowSupport (μ i)
      (∀ i, F.IsTangentFlowAtInfinity t x (U i)) → (∀ i, (U i).flow.IsFutureContinuous) →
      (∀ i, (U i).flow.IsHConcentrated H) →
      (∀ T : ℝ, 0 < T → Tendsto (fun i => modelWindowDistance (U i) Q T) atTop (𝓝 0)) →
      ∃ i, Nonempty (RoundSliceMarking (U i) (-1)))
    (W : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))) (hw : ∀ i, F.IsTangentFlowAtInfinity t x (W i))
    (hfull : ∀ i, (W i).times = Iic 0) (hf : ∀ i, (W i).flow.IsFutureContinuous)
    (hH : ∀ i, (W i).flow.IsHConcentrated H)
    (hl : ∀ T : ℝ, 0 < T → Tendsto (fun i => modelWindowDistance (W i) Q T) atTop (𝓝 0)) :
    ∃ i, Nonempty (RoundSliceMarking (W i) (-1)) := by
  let hd i := (hfull i).symm.subset
  let Y i := (W i).flow.restrict (hd i)
  let μ (i : ℕ) : (Y i).ConjugateHeatFlow := (W i).conjugate.restrict (W i).flow (hd i)
  let U i := ofConjugateHeatFlowSupport (μ i)
  let e i := (W i).toFullSupportPairIsometry (hd i)
  have htime (i : ℕ) {r : ℝ} (hr : r ≤ 0) : r ∈ (e i).times := by
    rw [(W i).toFullSupportPairIsometry_times]
    exact hr
  let J i := fullSupportFlowIsometry (μ i) (fun t => (W i).fullSupport ⟨t, hd i t.2⟩)
  obtain ⟨i,⟨m⟩⟩ := hs Y μ (fun i => by
    obtain ⟨c,hc,hz,hcV⟩ := hw i
    exact ⟨c,hc,hz,hcV.of_aeIsometry (e i) (htime i le_rfl)⟩)
    (fun i s => ((J i).isFutureContinuousAt_iff s).mpr
      ((hf i _).restrict (W i).flow (hd i) s))
    (fun i => ((J i).isHConcentrated_iff H).mpr ((hH i).restrict (W i).flow (hd i)))
    (fun T hT => (hl T hT).congr fun i => modelWindowDistance_eq_of_aeIsometry Q (e i) T)
  let k := (e i).iso.slice ⟨-1,htime i (by norm_num)⟩
  refine ⟨i,⟨⟨(e i).subset_left (htime i (by norm_num)),m.neg,k.toEquiv.trans m.equiv,?_⟩⟩⟩
  intro y z
  exact (k.isometry.edist_eq y z).symm.trans (m.metric _ _)

end BryantBlueprint.SphericalEnd
