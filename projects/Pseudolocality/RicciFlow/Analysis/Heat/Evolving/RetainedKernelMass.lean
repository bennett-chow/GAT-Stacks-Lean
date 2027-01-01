/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelMeasurable
import RicciFlow.Analysis.Heat.Evolving.CoreMass
import RicciFlow.Analysis.Heat.Evolving.ClosedKernelLaterMass

/-! # Original-volume mass of the retained zero-extended kernels -/
noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ} {L : Set M}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The original earlier-volume mass of every retained scalar approximant is
at most one, including points outside its core and both original time endpoints. -/
theorem ClosedKernelCore.lintegral_pullbackKernel_earlier_le_one
    (A : ClosedKernelCore.{u} J g a b L C)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
    (∫⁻ y, ENNReal.ofReal (A.pullbackKernel x t y s)
      ∂riemannianVolumeMeasure I M (g s)) ≤ 1 := by
  classical
  by_cases hx : x ∈ A.source
  · let : SigmaCompactSpace A.source := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I A.source.isOpen)
    have hm := map_riemannianVolumeMeasure_restrictOpen (g s) A.source
    have ho : _root_.Topology.IsOpenEmbedding (Subtype.val : A.source → M) :=
      A.source.isOpen.isOpenEmbedding_subtypeVal
    have he : MeasurableEmbedding (Subtype.val : A.source → M) := ho.measurableEmbedding
    have hi : ∀ y, ENNReal.ofReal (A.pullbackKernel x t y s) =
        (A.source : Set M).indicator (fun y => ENNReal.ofReal (A.pullbackKernel x t y s)) y := by
      intro y
      by_cases hy : y ∈ A.source
      · simp only [indicator_of_mem hy]
      · simp only [indicator_of_notMem hy, ClosedKernelCore.pullbackKernel,
          dite_eq_left hx, dite_eq_right hy, ENNReal.ofReal_zero]
    calc
      _ = ∫⁻ y in (A.source : Set M), ENNReal.ofReal (A.pullbackKernel x t y s)
          ∂riemannianVolumeMeasure I M (g s) := by
        rw [show (fun y => ENNReal.ofReal (A.pullbackKernel x t y s)) =
          (A.source : Set M).indicator (fun y => ENNReal.ofReal (A.pullbackKernel x t y s))
          from funext hi, lintegral_indicator A.source.isOpen.measurableSet]
        apply lintegral_congr
        intro y
        exact hi y
      _ = ∫⁻ y : A.source, ENNReal.ofReal
          (A.kernel (A.core ⟨x, hx⟩).val t (A.core y).val s)
          ∂riemannianVolumeMeasure I A.source ((g s).restrictOpen A.source) := by
        rw [← hm, he.lintegral_map]
        apply lintegral_congr
        intro y
        rw [A.pullbackKernel_eq ⟨x, hx⟩ y]
      _ ≤ 1 := lintegral_earlier_core_le_one (g s) A.metric A.isKernel A.source A.target
        A.core (A.pullback s) has hst htb (A.core ⟨x, hx⟩).val
  · simp only [ClosedKernelCore.pullbackKernel, dite_eq_right hx, ENNReal.ofReal_zero,
      lintegral_zero, zero_le]


/-- The original later-volume mass of every retained scalar approximant is
at most the volume-rate exponential, including points outside its core and both
original time endpoints. -/
theorem ClosedKernelCore.lintegral_pullbackKernel_later_le_exp
    (A : ClosedKernelCore.{u} J g a b L C)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y : M) :
    (∫⁻ x, ENNReal.ofReal (A.pullbackKernel x t y s)
      ∂riemannianVolumeMeasure I M (g t)) ≤ ENNReal.ofReal (Real.exp (C * (t - s))) := by
  classical
  by_cases hpoint : y ∈ A.source
  · let : SigmaCompactSpace A.source := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I A.source.isOpen)
    have hm := map_riemannianVolumeMeasure_restrictOpen (g t) A.source
    have ho : _root_.Topology.IsOpenEmbedding (Subtype.val : A.source → M) :=
      A.source.isOpen.isOpenEmbedding_subtypeVal
    have he : MeasurableEmbedding (Subtype.val : A.source → M) := ho.measurableEmbedding
    have hi : ∀ x, ENNReal.ofReal (A.pullbackKernel x t y s) =
        (A.source : Set M).indicator (fun x => ENNReal.ofReal (A.pullbackKernel x t y s)) x := by
      intro x
      by_cases hvar : x ∈ A.source
      · simp only [indicator_of_mem hvar]
      · simp only [indicator_of_notMem hvar, ClosedKernelCore.pullbackKernel,
          dite_eq_left hpoint, dite_eq_right hvar, ENNReal.ofReal_zero]
    calc
      _ = ∫⁻ x in (A.source : Set M), ENNReal.ofReal (A.pullbackKernel x t y s)
          ∂riemannianVolumeMeasure I M (g t) := by
        rw [show (fun x => ENNReal.ofReal (A.pullbackKernel x t y s)) =
          (A.source : Set M).indicator (fun x => ENNReal.ofReal (A.pullbackKernel x t y s))
          from funext hi, lintegral_indicator A.source.isOpen.measurableSet]
        apply lintegral_congr
        intro x
        exact hi x
      _ = ∫⁻ x : A.source, ENNReal.ofReal
          (A.kernel (A.core x).val t (A.core ⟨y, hpoint⟩).val s)
          ∂riemannianVolumeMeasure I A.source ((g t).restrictOpen A.source) := by
        rw [← hm, he.lintegral_map]
        apply lintegral_congr
        intro x
        rw [A.pullbackKernel_eq x ⟨y, hpoint⟩]
      _ ≤ ∫⁻ x, ENNReal.ofReal (A.kernel x t (A.core ⟨y, hpoint⟩).val s)
          ∂sliceVolume A.metric t := by
        simpa only [sliceVolume] using
          RicciFlow.Geometry.Metric.lintegral_core_le_of_pullback_metric
            (g t) (A.metric t) A.source A.target A.core (A.pullback t)
            (fun x => ENNReal.ofReal (A.kernel x t (A.core ⟨y, hpoint⟩).val s))
      _ ≤ ENNReal.ofReal (Real.exp (C * (t - s))) := by
        have hint : Integrable (fun x => A.kernel x t (A.core ⟨y, hpoint⟩).val s)
            (sliceVolume A.metric t) := by
          simpa only [mul_one] using A.isKernel.integrableLater s t has hst htb
            (A.core ⟨y, hpoint⟩).val (fun _ => 1) continuous_const
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun x => (A.isKernel.positive s t has hst htb x _).le)]
        exact ENNReal.ofReal_le_ofReal (closed_kernel_later_mass_le_exp A.metric
          A.analytic.adjointData (fun r hr x => (abs_le.mp (A.volumeRateBound r hr x)).2)
          has hst htb (A.core ⟨y, hpoint⟩).val)
  · have hz : (fun x => ENNReal.ofReal (A.pullbackKernel x t y s)) = fun _ => 0 := by
      funext x
      simp only [ClosedKernelCore.pullbackKernel, dite_eq_right hpoint]
      split_ifs <;> exact ENNReal.ofReal_zero
    rw [hz, lintegral_zero]
    exact zero_le

end RicciFlow.Analysis.Heat.Evolving
