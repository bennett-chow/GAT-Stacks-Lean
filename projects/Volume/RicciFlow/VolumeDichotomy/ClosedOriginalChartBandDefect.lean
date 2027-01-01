/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSpacetimeChartEnergy
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Detecting a spacetime defect on the same closed presentation

On an interior band the original conjugate measures vary weakly
continuously. A continuous nonnegative source observable therefore has
a measurable moving integral on all sufficiently late rows. The chart
identity uses only its global integral over the band and its values on
the prescribed metric and density comparisons.
-/
noncomputable section
open Set Filter Function MeasureTheory Bamler Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
universe u
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A spacetime energy which vanishes on the original bands forces its
continuous comparison limit to vanish throughout every open subwindow.
Early source rows and their behavior outside the band are unrestricted. -/
theorem original_chart_defect_eq_zero_on_band
    {a b : ℝ} (hb : b < h) {J : Set ℝ} (hJ : IsOpen J) (hband : J ⊆ Icc a b)
    {B : Set M} (hB : IsOpen B) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (e : ℝ → ℕ → M → N) (hd : ∀ t ∈ J, ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e t i))
    (hi : ∀ t ∈ J, ∀ i, Injective (e t i)) (g : ℝ → SmoothRiemannianMetric (𝓡 d) M)
    (hg : ∀ t (ht : t ∈ J), MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (P.metric (σ i) t) (e t i) (hd t ht i)) (g t) (g t))
    (A : ℕ → ℝ → N → ℝ) (ha : ∀ i t x, 0 ≤ A i t x)
    (hac : ∀ᶠ i in atTop, ContinuousOn (Function.uncurry (A i)) (Icc a b ×ˢ univ))
    (u w : ℝ → M → ℝ) (hc : ContinuousOn (Function.uncurry u) (J ×ˢ B))
    (huc : ∀ t ∈ J, ∀ x ∈ B, Tendsto (fun i => A i t (e t i x)) atTop (𝓝 (u t x)))
    (hwc : ∀ t ∈ J, ∀ x ∈ B,
      Tendsto (fun i => P.sliceKernelDensity t (σ i) (e t i x)) atTop (𝓝 (w t x)))
    (hw : ∀ t ∈ J, ContinuousOn (w t) B) (hpos : ∀ t ∈ J, ∀ x ∈ B, 0 < w t x)
    (hzero : Tendsto (fun i => ∫⁻ t in Icc a b,
      ∫⁻ y, ENNReal.ofReal (A i t y) ∂P.sliceKernel t (σ i)) atTop (𝓝 0)) :
    ∀ t ∈ J, ∀ x ∈ B, u t x = 0 := by
  classical
  let : BorelSpace N := ⟨rfl⟩
  let A' (i : ℕ) := if ContinuousOn (Function.uncurry (A i)) (Icc a b ×ˢ univ) then A i else 0
  have he : ∀ᶠ i in atTop, A' i = A i := hac.mono fun _ H => ite_eq_left H
  have hct (i : ℕ) : ContinuousOn (Function.uncurry (A' i)) (Icc a b ×ˢ univ) := by
    by_cases H : ContinuousOn (Function.uncurry (A i)) (Icc a b ×ˢ univ)
    · simpa only [A', ite_eq_left H] using H
    · simp only [A', ite_eq_right H]
      exact continuousOn_const
  have hp (i : ℕ) (t : ℝ) (x : N) : 0 ≤ A' i t x := by
    dsimp only [A']
    split_ifs
    · exact ha i t x
    · exact le_rfl
  have hs (i : ℕ) {t : ℝ} (ht : t ∈ J) : Continuous (A' i t) := continuousOn_univ.mp
    ((hct i).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨hband ht, mem_univ x⟩))
  apply P.original_chart_defect_eq_zero_of_spacetime_energy hJ
    (fun _ ht => (hband ht).2.trans_lt hb)
    hB σ hσ e hd hi g hg A' (fun i _ ht => (hs i ht).measurable) hp u w hc
    (fun t ht x hx => (huc t ht x hx).congr'
      (he.mono fun i H => congrArg (fun f => f t (e t i x)) H.symm))
    hwc hw hpos
  · have depth : Tendsto (fun i => (P.depth (σ i) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp hσ.tendsto_atTop)
    filter_upwards [depth.eventually (eventually_ge_atTop (-a))] with i hleft
    let l := -((P.depth (σ i) : ℝ) + 1)
    have hl : l ≤ a := by dsimp [l]; linarith
    have hlh : l < h := by dsimp [l]; have := Nat.cast_nonneg (α := ℝ) (P.depth (σ i)); linarith
    let S := (P.ricciFlow (σ i)).locallySmooth
    have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric (σ i))
      ordConnected_Icc S l (left_mem_Icc.mpr hlh.le) h (right_mem_Icc.mpr hlh.le) hlh.le
    have hJ' : J ⊆ Icc l h := hband.trans (Icc_subset_Icc hl hb.le)
    have hf := hK.continuousOn_conjugate_moving_integral
      (S l (left_mem_Icc.mpr hlh.le) h (right_mem_Icc.mpr hlh.le) hlh.le) hlh le_rfl
      (P.pole (σ i)) hJ' (A' i) ((hct i).mono (prod_mono hband subset_rfl))
    apply ContinuousOn.aemeasurable _ hJ.measurableSet
    apply (ENNReal.continuous_ofReal.comp_continuousOn hf).congr
    intro t ht
    let μ := P.sliceKernel t (σ i)
    let : IsProbabilityMeasure μ :=
      hK.isProbabilityMeasure_conjugate (hJ' ht).1 (hJ' ht).2 le_rfl (P.pole (σ i))
    exact (ofReal_integral_eq_lintegral_ofReal
      ((hs i ht).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ (hp i t))).symm
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0 : ℝ≥0∞))
      tendsto_const_nhds hzero (Eventually.of_forall fun _ => bot_le)
    filter_upwards [he] with i hi'
    rw [hi']
    exact lintegral_mono_set hband

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
