/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineKernelOnSignedCurve
import RicciFlow.VolumeDichotomy.ClosedChartKernelDirectionalContinuity

/-! # The actual regular kernel on a later signed gradient curve -/
noncomputable section
open Set Filter Metric TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

/-- Joint continuity along a continuous pole curve and spatial smoothness at
each earlier point follow from the native regular two-point kernel. -/
theorem closedChart_kernel_regular_slices_along_curve (C : F.ChartCylinder) (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (s : C.chart.times) (hs' : (s : ℝ) ∈ interior C.chart.times)
    (W : Opens C.chart.Carrier) (X : ℝ → F.SpaceTime) {J : Set ℝ} (hx : ContinuousOn X J)
    (before : ∀ q, (s : ℝ) < ((X q).time : ℝ)) :
    let Z (y : W) := C.chart.toSpaceTime (y.val, s)
    let K (q : ℝ) (y : W) := F.regularPartHeatKernel (X q) (Z y)
    ContinuousOn (fun z : ℝ × W => K z.1 z.2) (J ×ˢ univ) ∧
      ∀ q, ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ (K q) := by
  intro Z K
  have hz : Continuous Z := C.chart.isOpenEmbedding_toSpaceTime.continuous.comp
    (continuous_subtype_val.prodMk continuous_const)
  have hadm : C.chart.times ∈ 𝓝[I] (s : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs')
  have hZ (y : W) : F.HasLocalDimension (Z y) C.chart.dim :=
    ⟨C.chart, rfl, hadm, ⟨(y.val, s), rfl⟩⟩
  have hc : ContinuousOn (fun z : ℝ × W => K z.1 z.2) (J ×ˢ univ) := by
    intro z hzin
    have hm : ContinuousWithinAt (fun q : ℝ × W => (X q.1, Z q.2)) (J ×ˢ univ) z :=
      ((hx.comp continuousOn_fst (fun _ h => h.1)) _ hzin).prodMk
        (hz.comp continuous_snd).continuousWithinAt
    exact (continuousAt_regularPartHeatKernel hI hIl C.dim_pos (hZ z.2) (x₀ := X z.1) (before z.1))
      |>.comp_continuousWithinAt (f := fun q : ℝ × W => (X q.1, Z q.2)) hm
  have hsm (t : ℝ) : ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ (K t) := by
    have htime := C.chart.mem_kernelTimes_of_mem_nhdsWithin hI hadm
      (C.chart.times_subset s.property) (X t).time.property (before t)
    have eqn : K t = fun y : W => C.chart.kernelDensity (X t) s y.val := funext fun y =>
      regularPartHeatKernel_toSpaceTime_eq hI hIl C.chart (X t) ⟨s.property, hadm⟩ (before t) y.val
    rw [eqn]
    exact ((C.chart.isConjugateHeatOn_kernelDensity (X t) htime htime le_rfl).sliceSmooth s
      ⟨le_rfl, le_rfl⟩).comp contMDiff_subtype_val
  exact ⟨hc, hsm⟩

/-- Pull joint continuity of the earlier directional derivative back along a
continuous later pole path separated from the earlier chart cylinder. -/
theorem closedChart_kernel_directional_along_curve
    (C : F.ChartCylinder) (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (s : C.chart.times) (hs : (s : ℝ) ∈ Icc C.τ₀ C.τ₁)
    (W : Opens C.chart.Carrier) (hW : (W : Set _) ⊆ (extChartAt (𝓡 C.chart.dim) C.center).source)
    {r : ℝ} (hr : r < C.radius)
    (hball : ∀ y : W, toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
      (extChartAt (𝓡 C.chart.dim) C.center y.val) ∈ closedBall C.ballCenter r)
    (m : SmoothRiemannianMetric (𝓡 C.chart.dim) W) (u : W → ℝ)
    (hu : ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ u)
    (X : ℝ → F.SpaceTime) {J : Set ℝ} (hx : ContinuousOn X J) (sep : ∀ t ∈ J, C.τ₂ < (X t).time) :
    ContinuousOn (fun z : ℝ × W => mvfderiv (𝓡 C.chart.dim)
      (fun y : W => F.regularPartHeatKernel (X z.1) (C.chart.toSpaceTime (y.val, s)))
      z.2 (gradientFun m u z.2)) (J ×ˢ univ) := by
  let H (p : F.SpaceTime) (y : W) := F.regularPartHeatKernel p (C.chart.toSpaceTime (y.val, s))
  let D (z : F.SpaceTime × W) := mvfderiv (𝓡 C.chart.dim) (H z.1) z.2 (gradientFun m u z.2)
  have hvel : ContinuousOn D ({p : F.SpaceTime | C.τ₂ < p.time} ×ˢ univ) :=
    closedChart_kernel_directional_velocity_continuousOn C hI hIl s hs W hW hr hball m u hu
  let points (z : ℝ × W) : F.SpaceTime × W := (X z.1, z.2)
  have hpoints : ContinuousOn points (J ×ˢ univ) :=
    (hx.comp continuousOn_fst (fun _ h => h.1)).prodMk continuousOn_snd
  have maps : MapsTo points (J ×ˢ univ) ({p : F.SpaceTime | C.τ₂ < p.time} ×ˢ univ) :=
    fun z hz => ⟨sep z.1 hz.1, mem_univ z.2⟩
  change ContinuousOn (D ∘ points) (J ×ˢ univ)
  exact ContinuousOn.comp (g := D) (f := points) hvel hpoints maps

set_option maxHeartbeats 1500000 in
-- The kernel is differentiated on two dependent regular chart domains.
/-- Compact heat commutation on the given earlier and later charts gives
the pointwise translation equation for their actual two-point kernel. The
joint continuity of its earlier spatial derivative is supplied by Bamler II. -/
theorem closedRegularChart_kernel_on_signed_gradient_curve
    (C : F.ChartCylinder) (B : F.RegularChart) (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (s : C.chart.times) (hs : (s : ℝ) ∈ Icc C.τ₀ C.τ₁) (hs' : (s : ℝ) ∈ interior C.chart.times)
    (d : B.times) (hd : C.τ₂ < d) (W : Opens C.chart.Carrier) (V : Opens B.Carrier)
    [SigmaCompactSpace W] (hW : (W : Set _) ⊆ (extChartAt (𝓡 C.chart.dim) C.center).source)
    {r : ℝ} (hr : r < C.radius)
    (hball : ∀ y : W, toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
      (extChartAt (𝓡 C.chart.dim) C.center y.val) ∈ closedBall C.ballCenter r)
    (u : W → ℝ) (v : V → ℝ) (hu : ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ u) :
    let m := (C.chart.metric s).restrictOpen W
    let g := (B.metric d).restrictOpen V
    let K (x : V) (y : W) := F.regularPartHeatKernel (B.toSpaceTime (x.val, d))
      (C.chart.toSpaceTime (y.val, s))
    let μ := riemannianVolumeMeasure (𝓡 C.chart.dim) W m
    let P (ψ : W → ℝ) (x : V) := ∫ y in tsupport ψ, K x y * ψ y ∂μ
    (∀ y, laplacian (LeviCivita m) m u y = 0) →
    (∀ ψ : W → ℝ, ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
      ContMDiff (𝓡 B.dim) 𝓘(ℝ) ∞ (P ψ) ∧ ∀ x : V,
      (∫ y in tsupport ψ, K x y * m.inner y (gradientFun m u y) (gradientFun m ψ y) ∂μ) =
        g.inner x (gradientFun g v x) (gradientFun g (P ψ) x)) →
    ∀ (γ : ℝ → V) {J : Set ℝ}, IsOpen J → IsMIntegralCurveOn γ (gradientFun g v) J →
      ∀ t ∈ J, ∀ y : W, HasDerivAt (fun q => K (γ q) y)
        (-mvfderiv (𝓡 C.chart.dim) (K (γ t)) y (gradientFun m u y)) t := by
  intro m g K μ P harm commute γ J hJ hγ
  let X (t : ℝ) := B.toSpaceTime ((γ t).val, d)
  have hx : ContinuousOn X J := B.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
    ((continuous_subtype_val.comp_continuousOn hγ.continuousOn).prodMk continuousOn_const)
  have before : ∀ q, (s : ℝ) < ((X q).time : ℝ) := fun _ => (hs.2.trans_lt C.lt₁₂).trans hd
  obtain ⟨hc, hsm⟩ := closedChart_kernel_regular_slices_along_curve C hI hIl s hs' W X hx before
  have directional := closedChart_kernel_directional_along_curve C hI hIl s hs W hW hr hball m u hu
    X hx (fun _ _ => hd)
  have tested (ψ : W → ℝ) (hψ : ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ ψ)
      (hcompact : HasCompactSupport ψ) (q : ℝ) (_ : q ∈ J) :
      MDifferentiableAt (𝓡 B.dim) 𝓘(ℝ) (P ψ) (γ q) ∧
        (∫ y in tsupport ψ, K (γ q) y * m.inner y (gradientFun m u y) (gradientFun m ψ y) ∂μ) =
          g.inner (γ q) (gradientFun g v (γ q)) (gradientFun g (P ψ) (γ q)) := by
    obtain ⟨smooth, eqn⟩ := commute ψ hψ hcompact
    exact ⟨smooth.mdifferentiable (by decide) _, eqn _⟩
  exact closedLine_kernel_derivative_on_signed_curve (d := B.dim) (k := C.chart.dim) (M := V)
    (A := W) g m u v hu harm γ hJ hγ K hc (fun q _ => hsm q) directional tested

end RicciFlow.VolumeDichotomy
