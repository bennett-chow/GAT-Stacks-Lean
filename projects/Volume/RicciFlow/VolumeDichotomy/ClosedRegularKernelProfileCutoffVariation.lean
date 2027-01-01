/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineKernelProfileCutoffVariation
import RicciFlow.VolumeDichotomy.ClosedRegularKernelOnSignedCurve
import RicciFlow.VolumeDichotomy.ClosedSignedChartHeatCommutation

/-! # Cutoff variation for the actual heat kernel at a moving regular pole -/
noncomputable section
open Set Filter Metric TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

/-- On a fixed earlier regular slice, the pole-parameter derivative of a
compactly tested smooth profile of the actual two-point density equals its
flux through the earlier cutoff. Both gradients come from the same signed
heat commutation on the prescribed charts. -/
theorem closedRegularChart_compact_kernel_profile_pairing_hasDerivAt
    (C : F.ChartCylinder) (B : F.RegularChart) (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (s : C.chart.times) (hs : (s : ℝ) ∈ Icc C.τ₀ C.τ₁) (hs' : (s : ℝ) ∈ interior C.chart.times)
    (d : B.times) (hd : C.τ₂ < d) (W : Opens C.chart.Carrier) (V : Opens B.Carrier)
    [SigmaCompactSpace W] (hW : (W : Set _) ⊆ (extChartAt (𝓡 C.chart.dim) C.center).source)
    {r : ℝ} (hr : r < C.radius)
    (hball : ∀ y : W, toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
      (extChartAt (𝓡 C.chart.dim) C.center y.val) ∈ closedBall C.ballCenter r)
    (u : C.chart.Carrier → ℝ) (v : B.Carrier → ℝ)
    (hu : ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ (u ∘ (Subtype.val : W → _)))
    (H : RegularChartSignedHeatCommutation C.chart B s.property d.property W V u v) :
    let m := (C.chart.metric s).restrictOpen W
    let g := (B.metric d).restrictOpen V
    let f := u ∘ (Subtype.val : W → _)
    let μ := riemannianVolumeMeasure (𝓡 C.chart.dim) W m
    (∀ x, laplacian (LeviCivita m) m f x = 0) →
    ∀ (γ : ℝ → V) {J : Set ℝ}, IsOpen J → IsMIntegralCurveOn γ (gradientFun g (v ∘ Subtype.val)) J →
    ∀ (Φ : ℝ → ℝ), ContDiff ℝ ∞ Φ → ∀ (χ : W → ℝ), ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ χ →
      HasCompactSupport χ → ∀ a ∈ J,
      let k (q : ℝ) (x : W) := F.regularPartHeatKernel (B.toSpaceTime ((γ q).val, d))
        (C.chart.toSpaceTime (x.val, s))
      HasDerivAt (fun q => ∫ x, χ x * Φ (k q x) ∂μ)
        (∫ x in tsupport χ, Φ (k a x) * m.inner x (gradientFun m f x)
          (gradientFun m χ x) ∂μ) a := by
  intro m g f μ harm γ J hJ hγ Φ hΦ χ hχ hc a ha k
  let X (q : ℝ) := B.toSpaceTime ((γ q).val, d)
  have moving : ContinuousOn X J := B.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
    ((continuous_subtype_val.comp_continuousOn hγ.continuousOn).prodMk continuousOn_const)
  have before : ∀ q, (s : ℝ) < ((X q).time : ℝ) := fun _ => (hs.2.trans_lt C.lt₁₂).trans hd
  obtain ⟨cont, smooth⟩ := closedChart_kernel_regular_slices_along_curve C hI hIl s hs' W X
    moving before
  refine closedLine_compact_kernel_profile_pairing_hasDerivAt m f hu harm k hJ cont
    (fun q _ => smooth q) ?_ ?_ Φ hΦ χ hχ hc ha
  · exact closedChart_kernel_directional_along_curve C hI hIl s hs W hW hr hball m f hu
      X moving (fun _ _ => hd)
  · exact closedRegularChart_kernel_on_signed_gradient_curve C B hI hIl s hs hs' d hd W V
      hW hr hball f (v ∘ Subtype.val) hu harm H γ hJ hγ

end RicciFlow.VolumeDichotomy
