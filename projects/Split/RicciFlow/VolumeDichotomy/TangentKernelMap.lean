/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentKernelBallScaling

/-! Every transition row of an actual based parabolic rescaling, pushed to
its full original slice, is the original transition kernel. This is a kernel
identity for arbitrary points and pairs of actual times, not merely an
identity of distinguished probabilities. -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Exact affine physical clock of each actual based rescaled source time. -/
@[simp] theorem rescaledPointedOldTime_coe {I : Set ℝ} (G : MetricFlow.{u} I)
    (b : I) (z : G.Slice b) (c : ℝ≥0) [NeZero c]
    (s : (G.rescaledPointedPair b z c).times) :
    (rescaledPointedOldTime G b z c s : ℝ) = (b : ℝ)+(s : ℝ)/(c : ℝ)^2 := by
  change ((s : ℝ)-(-((c : ℝ)^2*b)))/(c : ℝ)^2 = _
  rw [sub_neg_eq_add,add_div,mul_div_cancel_left₀ _ (sq_scale_pos (c := c)).ne']
  exact add_comm _ _

/-- Exact original-time order for the true normalized source clocks. -/
theorem rescaledPointedOldTime_le {I : Set ℝ} (G : MetricFlow.{u} I) (b : I) (z : G.Slice b)
    (c : ℝ≥0) [NeZero c] (s t : (G.rescaledPointedPair b z c).times) (hst : s ≤ t) :
    rescaledPointedOldTime G b z c s ≤ rescaledPointedOldTime G b z c t :=
  parabolicPreTime_le_iff.mpr hst

/-- Forgetting scale and intrinsic support transports every true normalized
kernel to the exact original kernel between the corresponding actual times. -/
theorem rescaledPointedPair_map_kernel
    {I : Set ℝ} (G : MetricFlow.{u} I) (b : I) (z : G.Slice b)
    (c : ℝ≥0) [NeZero c] (s t : (G.rescaledPointedPair b z c).times)
    (hst : s ≤ t) (x : (G.rescaledPointedPair b z c).flow.Slice t) :
    ((G.rescaledPointedPair b z c).flow.kernel s t hst x).map (fun y => y.val.val) =
      G.kernel
        ⟨rescaledPointedOldTime G b z c s,(rescaledPointedOldTime G b z c s).property.1⟩
        ⟨rescaledPointedOldTime G b z c t,(rescaledPointedOldTime G b z c t).property.1⟩
        (rescaledPointedOldTime_le G b z c s t hst) x.val.val := by
  let F := (G.pointedPastPair b z).flow
  let shift := -((c : ℝ)^2*b)
  have hscaled := F.map_symm_parabolicRescale_kernel c shift hst x
  have hmap :
      (((G.rescaledPointedPair b z c).flow.kernel s t hst x).map ScaledMetric.val) =
        G.supportFlow.kernel
          ⟨rescaledPointedOldTime G b z c s,(rescaledPointedOldTime G b z c s).property.1⟩
          ⟨rescaledPointedOldTime G b z c t,(rescaledPointedOldTime G b z c t).property.1⟩
          (rescaledPointedOldTime_le G b z c s t hst) x.val := hscaled
  have houter : Measurable
      (Subtype.val : G.supportFlow.Slice
        ⟨rescaledPointedOldTime G b z c s,(rescaledPointedOldTime G b z c s).property.1⟩ →
          G.Slice ⟨rescaledPointedOldTime G b z c s,
            (rescaledPointedOldTime G b z c s).property.1⟩) :=
    (G.supportFlow_measurableEmbedding _).measurable
  have hinner : Measurable
      (ScaledMetric.val : (G.rescaledPointedPair b z c).flow.Slice s →
        G.supportFlow.Slice
          ⟨rescaledPointedOldTime G b z c s,(rescaledPointedOldTime G b z c s).property.1⟩) :=
    ScaledMetric.measurable_val
      (X := G.supportFlow.Slice
        ⟨rescaledPointedOldTime G b z c s,(rescaledPointedOldTime G b z c s).property.1⟩)
      (c := c)
  have hcomp := Measure.map_map houter hinner
    (μ := (G.rescaledPointedPair b z c).flow.kernel s t hst x)
  exact hcomp.symm.trans
    ((congrArg (Measure.map Subtype.val) hmap).trans
      (G.supportFlow_map_kernel _ _ _ x.val))

end RicciFlow.VolumeDichotomy
