/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularKernelOnSignedCurve
import RicciFlow.VolumeDichotomy.ClosedLineKernelOnTwoTranslations
import RicciFlow.VolumeDichotomy.ClosedSignedChartHeatCommutation

/-! # Invariance of the physical two-point kernel under simultaneous local translation -/
noncomputable section
open Set Filter Metric TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The actual two-point kernel is constant along simultaneous translations of
its earlier and later arguments on regular charts. The two curves may follow
their signed gradients for any common connected open parameter interval. -/
theorem closedRegularChart_kernel_constant_under_simultaneous_translation
    (C : F.ChartCylinder) (B : F.RegularChart) (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (s : C.chart.times) (hs : (s : ℝ) ∈ Icc C.τ₀ C.τ₁) (hs' : (s : ℝ) ∈ interior C.chart.times)
    (d : B.times) (hd : C.τ₂ < d) (W : Opens C.chart.Carrier) (V : Opens B.Carrier)
    (hW : (W : Set _) ⊆ (extChartAt (𝓡 C.chart.dim) C.center).source)
    {r : ℝ} (hr : r < C.radius)
    (hball : ∀ y : W, toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
      (extChartAt (𝓡 C.chart.dim) C.center y.val) ∈ closedBall C.ballCenter r)
    (u : C.chart.Carrier → ℝ) (v : B.Carrier → ℝ)
    (hu : ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ (u ∘ (Subtype.val : W → _)))
    (H : RegularChartSignedHeatCommutation C.chart B s.property d.property W V u v) :
    let m := (C.chart.metric s).restrictOpen W
    let g := (B.metric d).restrictOpen V
    (∀ z : W, laplacian (LeviCivita m) m (u ∘ Subtype.val) z = 0) →
    ∀ (η : ℝ → W) (γ : ℝ → V) {J : Set ℝ}, IsOpen J → IsPreconnected J →
      IsMIntegralCurveOn η (gradientFun m (u ∘ Subtype.val)) J →
      IsMIntegralCurveOn γ (gradientFun g (v ∘ Subtype.val)) J →
      ∀ a ∈ J, ∀ b ∈ J,
        F.regularPartHeatKernel (B.toSpaceTime ((γ a).val, d))
            (C.chart.toSpaceTime ((η a).val, s)) =
          F.regularPartHeatKernel (B.toSpaceTime ((γ b).val, d))
            (C.chart.toSpaceTime ((η b).val, s)) := by
  let _ : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 C.chart.dim) W.isOpen)
  intro m g harm η γ J hJ hj hη hγ
  let X (t : ℝ) := B.toSpaceTime ((γ t).val, d)
  let K (t : ℝ) (z : W) := F.regularPartHeatKernel (X t) (C.chart.toSpaceTime (z.val, s))
  have hx : ContinuousOn X J := B.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
    ((continuous_subtype_val.comp_continuousOn hγ.continuousOn).prodMk continuousOn_const)
  have before : ∀ q, (s : ℝ) < ((X q).time : ℝ) := fun _ => (hs.2.trans_lt C.lt₁₂).trans hd
  obtain ⟨_, smooth⟩ := closedChart_kernel_regular_slices_along_curve C hI hIl s hs' W X hx before
  refine closedLine_kernel_on_two_translations K (gradientFun m (u ∘ Subtype.val)) hJ hj
    (fun q _ => (smooth q).mdifferentiable (by decide)) ?_ ?_ η hη
  · exact closedChart_kernel_directional_along_curve C hI hIl s hs W hW hr hball m
      (u ∘ Subtype.val) hu X hx (fun _ _ => hd)
  · exact closedRegularChart_kernel_on_signed_gradient_curve C B hI hIl s hs hs' d hd W V hW
      hr hball (u ∘ Subtype.val) (v ∘ Subtype.val) hu harm H γ hJ hγ

end RicciFlow.VolumeDichotomy
