/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWeightedChartEnergy
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Vanishing spacetime defects on the original convergence charts

The source energy can concentrate at exceptional individual times.
Fatou in time, followed by positivity of the ordinary chart volumes and
continuity, gives the limit identity at every interior spacetime point.
The embeddings and the row subsequence are the same for densities,
metrics, and the tested observable.
-/
noncomputable section
open Set Filter Function MeasureTheory Bamler Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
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

/-- No time-by-time energy decay on the source is required. The integral
of the global nonnegative defects on the fixed band suffices, and a
continuous limit defect then vanishes at each time of the open window. -/
theorem original_chart_defect_eq_zero_of_spacetime_energy
    {J : Set ℝ} (hJ : IsOpen J) (hpast : J ⊆ Iio h) {B : Set M} (hB : IsOpen B)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (e : ℝ → ℕ → M → N)
    (hd : ∀ t ∈ J, ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e t i))
    (hi : ∀ t ∈ J, ∀ i, Injective (e t i)) (g : ℝ → SmoothRiemannianMetric (𝓡 d) M)
    (hg : ∀ t (ht : t ∈ J), MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (P.metric (σ i) t) (e t i) (hd t ht i)) (g t) (g t))
    (A : ℕ → ℝ → N → ℝ) (ham : ∀ i t, t ∈ J → Measurable (A i t)) (ha : ∀ i t x, 0 ≤ A i t x)
    (u w : ℝ → M → ℝ) (hc : ContinuousOn (Function.uncurry u) (J ×ˢ B))
    (huc : ∀ t ∈ J, ∀ x ∈ B, Tendsto (fun i => A i t (e t i x)) atTop (𝓝 (u t x)))
    (hwc : ∀ t ∈ J, ∀ x ∈ B,
      Tendsto (fun i => P.sliceKernelDensity t (σ i) (e t i x)) atTop (𝓝 (w t x)))
    (hw : ∀ t ∈ J, ContinuousOn (w t) B) (hpos : ∀ t ∈ J, ∀ x ∈ B, 0 < w t x) :
    let G (i : ℕ) (t : ℝ) := ∫⁻ y, ENNReal.ofReal (A i t y) ∂P.sliceKernel t (σ i)
    (∀ᶠ i in atTop, AEMeasurable (G i) (volume.restrict J)) →
    Tendsto (fun i => ∫⁻ t in J, G i t) atTop (𝓝 0) →
    ∀ t ∈ J, ∀ x ∈ B, u t x = 0 := by
  classical
  intro G hm hzero
  let G' (i : ℕ) := if AEMeasurable (G i) (volume.restrict J) then G i else 0
  have hm' (i : ℕ) : AEMeasurable (G' i) (volume.restrict J) := by
    by_cases H : AEMeasurable (G i) (volume.restrict J)
    · simpa only [G', ite_eq_left H] using H
    · simp only [G', ite_eq_right H]
      exact aemeasurable_zero
  have he : ∀ᶠ i in atTop, G' i = G i := hm.mono fun i H => ite_eq_left H
  have hz' : Tendsto (fun i => ∫⁻ t in J, G' i t) atTop (𝓝 0) :=
    hzero.congr' (he.mono fun i H => congrArg (fun v : ℝ → ℝ≥0∞ => ∫⁻ t in J, v t) H.symm)
  have hz : ∫⁻ t in J, liminf (fun i => G' i t) atTop = 0 :=
    le_antisymm ((lintegral_liminf_le' hm').trans_eq hz'.liminf_eq) bot_le
  have hzlim := (lintegral_eq_zero_iff' (AEMeasurable.liminf hm')).mp hz
  let : BorelSpace M := ⟨rfl⟩
  have hslice : ∀ᵐ t ∂volume.restrict J, EqOn (u t) 0 B := by
    filter_upwards [hzlim, ae_restrict_mem (μ := volume) hJ.measurableSet] with t ht htJ
    let μ := riemannianVolumeMeasure (𝓡 d) M (g t)
    let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g t)
    have bound := P.original_weighted_chart_energy_le_liminf (hpast htJ) σ hσ (e t) (hd t htJ)
      (hi t htJ) (g t) (hg t htJ) (fun i => A i t) (fun i => ham i t htJ) (fun i => ha i t)
      (u t) (w t) hB.measurableSet (huc t htJ) (hwc t htJ)
    have le' : liminf (fun i => G i t) atTop ≤ liminf (fun i => G' i t) atTop :=
      liminf_le_liminf (he.mono fun i H => by rw [H])
    have hsp : ∫⁻ x in B, ENNReal.ofReal (w t x * u t x) ∂μ = 0 :=
      le_antisymm ((bound.trans le').trans_eq ht) bot_le
    have hux : ContinuousOn (u t) B :=
      hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨htJ,hx⟩)
    have hmsp := (ENNReal.continuous_ofReal.comp_continuousOn
      ((hw t htJ).mul hux)).aemeasurable hB.measurableSet (μ := μ)
    apply Measure.eqOn_open_of_ae_eq (μ := μ) _ hB hux continuousOn_const
    filter_upwards [(lintegral_eq_zero_iff' hmsp).mp hsp, ae_restrict_mem hB.measurableSet]
      with x hx hxB
    have hnon : 0 ≤ u t x := ge_of_tendsto (huc t htJ x hxB)
      (Eventually.of_forall (fun i => ha i t (e t i x)))
    exact le_antisymm (nonpos_of_mul_nonpos_right (ENNReal.ofReal_eq_zero.mp hx)
      (hpos t htJ x hxB)) hnon
  intro t ht x hx
  have htcont : ContinuousOn (fun q => u q x) J :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,hx⟩)
  exact Measure.eqOn_open_of_ae_eq (μ := volume) (hslice.mono fun q H => H hx)
    hJ htcont continuousOn_const ht

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
