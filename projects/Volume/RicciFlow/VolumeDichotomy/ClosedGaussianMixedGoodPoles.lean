/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalGoodPoleSelection
import RicciFlow.VolumeDichotomy.ClosedIntermediatePoleGaussianMarginal
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPositiveKernelCore

import RicciFlow.VolumeDichotomy.ClosedIntermediatePoleHessianDecay

/-! # One approximating pole for every Fourier mode at a prescribed chart point -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Structure RicciFlow.Geometry.Operator
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Near each specified chart point, choose a single sequence of original poles
on which both splitting defects vanish. It works for every later choice of
horizontal test and Fourier mode. -/
theorem closedStrongLine_exists_poles_with_vanishing_gram_and_hessian
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) {J : Set ℝ} (R : MetricFlowPair J)
    (φ : R.flow.RegularChart) (t : φ.times) (acc : IsLeftAccumulationTime R.times t.val)
    {s : ℝ} (hst : s < t.val) (hth : t.val < h) (x₀ : φ.Carrier)
    (ξ : ℕ → ℕ) (hξ : Tendsto ξ atTop atTop) :
    let H (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (H n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ c : RegularSliceComparison (φ.metric t.val) x₀ (fun i => g (ξ i) t.val)
        (fun i => conjugateKernelMeasure (g (ξ i)) (H (ξ i)) h (p (ξ i)) t.val)
        (fun B => (R.conjugate.probability ⟨t.val,φ.times_subset t.property⟩ : Measure _).real
          (φ.slice t '' B)), ∀ x : c.domain,
    let n (i : ℕ) := ξ (c.seq i)
    let ν i (z : N) r := conjugateKernelMeasure (g (n i)) (H (n i)) t.val z r
    let G i (z : N) := ∫⁻ r in Icc s t.val, ∫⁻ w, ENNReal.ofReal
      |normGradSqFun (g (n i) r) (y (n i) 0 r) w - 1| ∂ν i z r
    let A i (z : N) := ∫⁻ r in Icc s t.val, ∫⁻ w, ENNReal.ofReal
      (normSq0S (g (n i) r) w 2 (hessTensorAt (g (n i) r) (y (n i) 0 r) w)) ∂ν i z r
    ∃ z : ℕ → c.domain, Tendsto z atTop (𝓝 x) ∧
      Tendsto (fun i => G i (c.embed i (z i))) atTop (𝓝 0) ∧
      Tendsto (fun i => A i (c.embed i (z i))) atTop (𝓝 0) := by
  intro H split c x n ν G A
  have late : Tendsto n atTop atTop := hξ.comp c.strict.tendsto_atTop
  have inside : ∀ᶠ _ : ℕ in atTop, t.val ∈ Icc t.val h ∧ s < t.val :=
    .of_forall fun _ => ⟨⟨le_rfl,hth.le⟩,hst⟩
  have gram := (closedStrongLine_gram_defect_at_intermediate_poles hh g hg p hlim y hst.le hth
    (fun _ => t.val) inside split).comp late
  have hess := (closedStrongLine_hessian_defect_at_intermediate_poles hh g hg p hlim y hst.le hth
    (fun _ => t.val) inside split).comp late
  let μ i := conjugateKernelMeasure (g (n i)) (H (n i)) h (p (n i)) t.val
  have gmean : Tendsto (fun i => ∫⁻ z, G i z ∂μ i) atTop (𝓝 0) := gram
  have amean : Tendsto (fun i => ∫⁻ z, A i z ∂μ i) atTop (𝓝 0) := hess
  obtain ⟨ε,hε,band⟩ := closedStrongLine_exists_band hst.le hth
  have measurableG : ∀ᶠ i in atTop, Measurable (G i) := by
    have cont := closedStrongLine_eventually_continuous_defects hh g hg p hlim y hε split
    have available := closedStrongLine_eventually_contains_physical_band hst.le hth hlim
    filter_upwards [late.eventually cont,late.eventually available] with i hc inc
    have src := inc.trans (closedStrongLineAdmissibleDefect_window hh δ (n i))
    have hs := src (left_mem_Icc.mpr hst.le)
    have top : h ∈ (closedPoleSlab (n i) h hh).carrier := ⟨hs.1.trans hs.2,le_rfl⟩
    have hk := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g (n i)) ordConnected_Icc
      (hg (n i)).locallySmooth s hs h top hs.2
    exact (closedKernel_average_spacetime_error hk
      ((hg (n i)).locallySmooth s hs h top hs.2) le_rfl hst le_rfl hth.le le_rfl (p (n i))
      (fun r x => |normGradSqFun (g (n i) r) (y (n i) 0 r) x-1|)
      (hc.1.mono (prod_mono band Subset.rfl)) (fun _ _ _ => abs_nonneg _)).1
  have combined : Tendsto (fun i => ∫⁻ z, G i z + A i z ∂μ i) atTop (𝓝 0) := by
    have sum := gmean.add amean
    rw [zero_add] at sum
    exact sum.congr' (measurableG.mono fun i hi => (lintegral_add_left hi (A i)).symm)
  obtain ⟨z,hz,small⟩ := c.exists_poles_with_vanishing_mean_error x (fun C _ hC =>
    ClosedNoncollapsedLimitPresentation.positive_chart_neighborhood R φ t acc x.val _
      (c.domain.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hC))
    (fun i q => G i q + A i q) combined
  refine ⟨z,hz,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
      (fun _ => bot_le) (fun _ => le_self_add ..)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
      (fun _ => bot_le) (fun _ => le_add_self ..)

end RicciFlow.VolumeDichotomy
