/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularKernelProfileCutoffVariation
import RicciFlow.VolumeDichotomy.ClosedLineProductSupportedCutoffVariation
import RicciFlow.VolumeDichotomy.ClosedLineNormalizedEntropyCutoff

/-! # The signed variation of the physical truncated Nash density

Bamler III, `eq_fsetaefs`, at one earlier time. The normalization is the
four-dimensional factor `(4π(d-s))²`. The pole moves inside the later chart,
while the metric, volume and cutoff in the pairing stay on the earlier slice.
-/
noncomputable section
open Set Filter Metric TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

/-- The exact first variation for the four-dimensional Nash integrand and
the local signed heat commutation. Compactness concerns the product of the
cutoff and this integrand near the chosen pole parameter. -/
theorem closedRegularChart_truncated_nash_cutoff_variation
    (C : F.ChartCylinder) (B : F.RegularChart) (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (s : C.chart.times) (hs : (s : ℝ) ∈ Icc C.τ₀ C.τ₁) (hs' : (s : ℝ) ∈ interior C.chart.times)
    (d : B.times) (hd : C.τ₂ < d) (W : Opens C.chart.Carrier) (V : Opens B.Carrier)
    [SigmaCompactSpace W] (hW : (W : Set _) ⊆ (extChartAt (𝓡 C.chart.dim) C.center).source)
    {r : ℝ} (hr : r < C.radius)
    (hball : ∀ z : W, toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
      (extChartAt (𝓡 C.chart.dim) C.center z.val) ∈ closedBall C.ballCenter r)
    (u : C.chart.Carrier → ℝ) (v : B.Carrier → ℝ)
    (hu : ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ (u ∘ (Subtype.val : W → _)))
    (H : RegularChartSignedHeatCommutation C.chart B s.property d.property W V u v)
    {δ : ℝ} (hδ : 0 < δ) :
    let m := (C.chart.metric s).restrictOpen W
    let g := (B.metric d).restrictOpen V
    let f := u ∘ (Subtype.val : W → _)
    let μ := riemannianVolumeMeasure (𝓡 C.chart.dim) W m
    (∀ x, laplacian (LeviCivita m) m f x = 0) →
    ∀ (γ : ℝ → V) {J : Set ℝ}, IsOpen J → IsMIntegralCurveOn γ (gradientFun g (v ∘ Subtype.val)) J →
      ∀ a ∈ J, ∀ χ : W → ℝ, ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ χ →
      let w (q : ℝ) (x : W) := closedLineTruncatedNashDensity δ ((4 * Real.pi * ((d : ℝ) - s))^2)
        (F.regularPartHeatKernel (B.toSpaceTime ((γ q).val, d)) (C.chart.toSpaceTime (x.val, s)))
      (∃ K : Set W, IsCompact K ∧ ∀ᶠ q in 𝓝 a, Function.support (fun x => χ x * w q x) ⊆ K) →
      HasDerivAt (fun q => ∫ x, χ x * w q x ∂μ)
        (∫ x, w a x * m.inner x (gradientFun m f x) (gradientFun m χ x) ∂μ) a := by
  intro m g f μ harm γ J hJ hγ a ha χ hχ w support
  obtain ⟨K,hK,hsupp⟩ := support
  let c : ℝ := (4 * Real.pi * ((d : ℝ) - s))^2
  have older : (s : ℝ) < d := (hs.2.trans_lt C.lt₁₂).trans hd
  have age : 0 < (d : ℝ) - s := sub_pos.mpr older
  have hΦ := closedLineTruncatedNashDensity_contDiff (c := c) (δ := δ)
    (by dsimp only [c]; positivity) hδ
  refine closedLine_product_supported_cutoff_variation m f w a ?_ χ hχ hK hsupp ?_
  · apply hΦ.continuous.comp
    let X := B.toSpaceTime ((γ a).val,d)
    have near : C.chart.times ∈ 𝓝[I] (s : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs')
    have htime := C.chart.mem_kernelTimes_of_mem_nhdsWithin hI near
      (C.chart.times_subset s.property) X.time.property older
    have smooth := ((C.chart.isConjugateHeatOn_kernelDensity X htime htime le_rfl).sliceSmooth s
      ⟨le_rfl,le_rfl⟩).comp (contMDiff_subtype_val (U := W))
    exact smooth.continuous.congr fun x => (regularPartHeatKernel_toSpaceTime_eq hI hIl C.chart X
      ⟨s.property,near⟩ older x.val).symm
  · intro ψ hψ hc
    exact closedRegularChart_compact_kernel_profile_pairing_hasDerivAt C B hI hIl s hs hs' d hd W V
      hW hr hball u v hu H harm γ hJ hγ (closedLineTruncatedNashDensity δ c) hΦ ψ hψ hc a ha

end RicciFlow.VolumeDichotomy
