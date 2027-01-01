/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalGoodPoleSelection
import RicciFlow.VolumeDichotomy.ClosedIntermediatePoleGaussianMarginal
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPositiveKernelCore

/-! # One approximating pole for every Fourier mode at a prescribed chart point -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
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

/-- Choose physical later poles on the prescribed comparison approaching any given
chart coordinate. The choice uses the unit-gradient defect and works for all
translated cosines at once. Positivity comes from the actual slice measure. -/
theorem closedStrongLine_exists_gaussian_poles_on_chart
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
    ∃ z : ℕ → c.domain, Tendsto z atTop (𝓝 x) ∧ ∀ k θ : ℝ,
      let n (i : ℕ) := ξ (c.seq i)
      Tendsto (fun i => ENNReal.ofReal
        |(∫ a, Real.cos (k*a-θ)
          ∂ProbabilityTheory.gaussianReal (y (n i) 0 t.val (c.embed i (z i)))
          (2 * Real.toNNReal (t.val-s))) -
          ∫ w, Real.cos (k*y (n i) 0 s w-θ)
            ∂conjugateKernelMeasure (g (n i)) (H (n i)) t.val (c.embed i (z i)) s|)
        atTop (𝓝 0) := by
  intro H split c x
  let n (i : ℕ) := ξ (c.seq i)
  have late : Tendsto n atTop atTop := hξ.comp c.strict.tendsto_atTop
  let D (i : ℕ) (z : N) := ∫⁻ q in Icc s t.val, ∫⁻ w,
    ENNReal.ofReal |normGradSqFun (g (n i) q) (y (n i) 0 q) w - 1|
      ∂conjugateKernelMeasure (g (n i)) (H (n i)) t.val z q
  have gram := closedStrongLine_gram_defect_at_intermediate_poles hh g hg p hlim y hst.le hth
    (fun _ => t.val) (.of_forall fun _ => ⟨⟨le_rfl,hth.le⟩,hst⟩) split
  obtain ⟨z,hz,hD⟩ := c.exists_poles_with_vanishing_mean_error x (fun C _ hC =>
    ClosedNoncollapsedLimitPresentation.positive_chart_neighborhood R φ t acc x.val _
      (c.domain.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hC)) D (gram.comp late)
  refine ⟨z,hz,?_⟩
  intro k θ
  have small := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (k^2)) hD
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at small
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0 : ℝ≥0∞))
    tendsto_const_nhds small (.of_forall fun _ => bot_le)
  have band := closedStrongLine_eventually_contains_physical_band hst.le hth hlim
  filter_upwards [late.eventually band,late.eventually split] with i inside row
  have src := inside.trans (closedStrongLineAdmissibleDefect_window hh δ (n i))
  have hs := src (left_mem_Icc.mpr hst.le)
  have ht := src (right_mem_Icc.mpr hst.le)
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g (n i)) ordConnected_Icc
    (hg (n i)).locallySmooth s hs t.val ht hst.le
  apply closedLine_gaussian_marginal_gram_bound hK ((hg (n i)).locallySmooth s hs t.val ht hst.le)
    le_rfl hst le_rfl (c.embed i (z i)) (y (n i) 0) k θ
    ((row.smooth 0).mono (prod_mono inside Subset.rfl))
  intro q hq w
  exact (row.heat 0 q (inside (Ioo_subset_Icc_self hq)) w).hasDerivAt
    (mem_of_superset (Icc_mem_nhds hq.1 hq.2) inside)

end RicciFlow.VolumeDichotomy
