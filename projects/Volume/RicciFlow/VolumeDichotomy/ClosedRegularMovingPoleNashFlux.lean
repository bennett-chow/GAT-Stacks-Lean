/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularTruncatedNashCutoffVariation
import RicciFlow.VolumeDichotomy.ClosedLineTruncatedNashCutoffFlux

/-! # The ordinary shell cost at a moving native pole

Apply the first variation and the ordinary slice shell estimate to the
same chart, signed coordinate, kernel, and cutoff. The numerical height
may be fixed before any chart is chosen. The kernel time difference
is the square of the length scale in the four-dimensional normalization.
-/
noncomputable section
open Set Filter Metric TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

/-- For a prescribed positive height bound valid on a fixed age band,
the actual derivative of the localized Nash pairing is bounded by its
ordinary shell volume times the cutoff-gradient cost. -/
theorem closedRegularChart_moving_pole_nash_flux_le
    {α β U H : ℝ} (hα : 0 < α) (hH : 0 ≤ H)
    (height : ∀ δ ρ z, ρ ∈ Icc α β → z ∈ Icc 0 U →
      |closedLineTruncatedNashDensity δ (closedLineFourDimensionalNashNormalization ρ) z| ≤ H)
    (C : F.ChartCylinder) (B : F.RegularChart) (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (s : C.chart.times) (hs : (s : ℝ) ∈ Icc C.τ₀ C.τ₁) (hs' : (s : ℝ) ∈ interior C.chart.times)
    (d : B.times) (hd : C.τ₂ < d) (age : Real.sqrt ((d : ℝ) - s) ∈ Icc α β)
    (W : Opens C.chart.Carrier) (V : Opens B.Carrier) [SigmaCompactSpace W]
    (hW : (W : Set _) ⊆ (extChartAt (𝓡 C.chart.dim) C.center).source)
    {b : ℝ} (hb : b < C.radius)
    (ball : ∀ y : W, toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
      (extChartAt (𝓡 C.chart.dim) C.center y.val) ∈ closedBall C.ballCenter b)
    (u : C.chart.Carrier → ℝ) (v : B.Carrier → ℝ)
    (hu : ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ (u ∘ (Subtype.val : W → _)))
    (comm : RegularChartSignedHeatCommutation C.chart B s.property d.property W V u v)
    {δ : ℝ} (hδ : 0 < δ) :
    let m := (C.chart.metric s).restrictOpen W
    let f := u ∘ (Subtype.val : W → _)
    let g := (B.metric d).restrictOpen V
    let μ := riemannianVolumeMeasure (𝓡 C.chart.dim) W m
    (∀ x, laplacian (LeviCivita m) m f x = 0) →
    (∀ x, m.inner x (gradientFun m f x) (gradientFun m f x) = 1) →
    ∀ (γ : ℝ → V) {J : Set ℝ}, IsOpen J → IsMIntegralCurveOn γ (gradientFun g (v ∘ Subtype.val)) J →
    ∀ a ∈ J, ∀ (χ : W → ℝ) (R : W → ℝ≥0∞) (r : ℝ≥0) (D : ℝ) (K : Set W),
      ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ χ → (∀ x, χ x ∈ Icc 0 1) →
      (∀ x, R x ≤ r → χ x = 0) → (∀ x, (2*r : ℝ≥0) ≤ R x → χ x = 1) →
      (∀ x, Real.sqrt (normGradSqFun m χ x) ≤ D/(r : ℝ)) → IsCompact K →
      let k (q : ℝ) (x : W) := F.regularPartHeatKernel (B.toSpaceTime ((γ q).val,d))
        (C.chart.toSpaceTime (x.val,s))
      let w (q : ℝ) (x : W) := closedLineTruncatedNashDensity δ ((4*Real.pi*((d : ℝ)-s))^2) (k q x)
      (∀ᶠ q in 𝓝 a, Function.support (fun x => χ x * w q x) ⊆ K) →
      (∀ x ∈ K, k a x ∈ Icc 0 U) →
      ∃ Dₐ : ℝ, HasDerivAt (fun q => ∫ x, χ x * w q x ∂μ) Dₐ a ∧
        |Dₐ| ≤ H * ((D/(r : ℝ)) * μ.real (K ∩ {x | (r : ℝ≥0∞) < R x ∧ R x < (2*r : ℝ≥0)})) := by
  intro m f g μ harmonic unit γ J hJ curve a ha χ R r D K hχ range zero one grad
    compact k w supp cap
  let A := (d : ℝ) - s
  have older : (s : ℝ) < d := (hs.2.trans_lt C.lt₁₂).trans hd
  have normal : closedLineFourDimensionalNashNormalization (Real.sqrt A) = (4*Real.pi*A)^2 := by
    rw [closedLineFourDimensionalNashNormalization,Real.sq_sqrt (sub_nonneg.mpr older.le)]
  have hk : Continuous (k a) := by
    let X := B.toSpaceTime ((γ a).val,d)
    have near : C.chart.times ∈ 𝓝[I] (s : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs')
    have htime := C.chart.mem_kernelTimes_of_mem_nhdsWithin hI near
      (C.chart.times_subset s.property) X.time.property older
    have smooth := ((C.chart.isConjugateHeatOn_kernelDensity X htime htime le_rfl).sliceSmooth s
      ⟨le_rfl,le_rfl⟩).comp (contMDiff_subtype_val (U := W))
    exact smooth.continuous.congr fun x => (regularPartHeatKernel_toSpaceTime_eq hI hIl C.chart X
      ⟨s.property,near⟩ older x.val).symm
  have supported : Function.support (fun x => closedLineTruncatedNashDensity δ
      (closedLineFourDimensionalNashNormalization (Real.sqrt A)) (k a x) * χ x) ⊆ K := by
    simpa only [normal, mul_comm _ (χ _)] using supp.self_of_nhds
  have cost := (closedLine_truncated_nash_cutoff_flux_of_height_bound hα hH height
    m f (k a) χ R δ (Real.sqrt A) D r K hδ age hk hu hχ range zero one grad unit compact
    supported cap).2
  have variation := closedRegularChart_truncated_nash_cutoff_variation C B hI hIl s hs hs' d hd W V
    hW hb ball u v hu comm hδ harmonic γ hJ curve a ha χ hχ ⟨K,compact,supp⟩
  refine ⟨_,variation,?_⟩
  simpa only [normal, m.symm _ (gradientFun m χ _) (gradientFun m f _)] using cost

end RicciFlow.VolumeDichotomy
