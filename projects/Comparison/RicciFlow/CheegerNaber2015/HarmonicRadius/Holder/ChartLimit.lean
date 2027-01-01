/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.ChartEstimate
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.InteriorConvergence

/-! # Strong local C¹,α harmonic-coordinate compactness with bounded Ricci -/

noncomputable section
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle Tensor.Coordinates
  Analysis.Schauder

variable {n : ℕ} {r m L : ℝ} {M : ℕ → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
    {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}

theorem IsSobolevChartLimit.entry_convergence
    {h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)} {σ : ℕ → ℕ}
    {G : C(coordinateBall n r, MetricCoefficients n)} (H : IsSobolevChartLimit h σ G)
    {K : Set (Coordinates n)} (hK : IsCompact K) (hKU : K ⊆ ball 0 r) (l t : ModelIndex n) :
    TendstoUniformlyOn (fun i => parameterScalar ((h (σ i)).chart.metricEntry l t))
      (limitEntry G l t) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := chartEntries_uniformCauchyOn h H.locallyUniform hK hKU (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with i hi x hx
  have hpt := (tendsto_chartEntries_at h H.locallyUniform (hKU hx) l t).1
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [Real.dist_eq]
  apply le_of_tendsto (hpt.sub_const _).abs
  filter_upwards [eventually_ge_atTop N] with s hs using (hN s hs i hi x hx l t).1

/-- One subsequence converges strongly on all compact subsets and at every
subcritical exponent, with derivatives taken from the actual limit metric. -/
structure IsHolderChartLimit (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    (σ : ℕ → ℕ) (G : C(coordinateBall n r, MetricCoefficients n)) : Prop
    extends IsSobolevChartLimit h σ G where
  contDiff : ∀ l t, ContDiffOn ℝ 1 (limitEntry G l t) (ball 0 r)
  fderiv_uniform : ∀ K : Set (Coordinates n), IsCompact K → K ⊆ ball 0 r → ∀ l t,
    TendstoUniformlyOn (fun s => fderiv ℝ (parameterScalar ((h (σ s)).chart.metricEntry l t)))
      (fderiv ℝ (limitEntry G l t)) atTop K
  holder : ∀ K : Set (Coordinates n), IsCompact K → K ⊆ ball 0 r → ∀ α : ℝ≥0, 0 < α → α < 1 →
    ∀ l t, ∃ C, HolderOnWith C α (fderiv ℝ (limitEntry G l t)) K
  seminorm_zero : ∀ K : Set (Coordinates n), IsCompact K → K ⊆ ball 0 r → ∀ α : ℝ≥0,
    0 < α → α < 1 → ∀ l t,
      Tendsto (fun s => eHolderSeminormOn α K
        (fderiv ℝ (parameterScalar ((h (σ s)).chart.metricEntry l t)) -
          fderiv ℝ (limitEntry G l t))) atTop (𝓝 0)

variable [NeZero (Module.finrank ℝ (Coordinates n))] [∀ i, SigmaCompactSpace (M i)]

theorem IsSobolevChartLimit.holderChartLimit
    {h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)} {σ : ℕ → ℕ}
    {G : C(coordinateBall n r, MetricCoefficients n)} (H : IsSobolevChartLimit h σ G) {N : ℝ}
    (hr : r ≤ 1) (hR : ∀ s (z : coordinateBall n r),
      Real.sqrt (normSq0S (g s) (φ s z) 2 (metricRicciAt (g s) (φ s z))) ≤ N) :
    IsHolderChartLimit h σ G := by
  have hhold (K : Set (Coordinates n)) (hK : IsCompact K) (hKU : K ⊆ ball 0 r)
      (α : ℝ≥0) (hα : 0 < α) (hα' : α < 1) (l t : ModelIndex n) :
      ∃ C, ∀ s, HolderOnWith C α
        (fderiv ℝ (parameterScalar ((h (σ s)).chart.metricEntry l t))) K := by
    obtain ⟨C, hC⟩ := exists_holderOnWith_chartMetric_fderiv hr h hR hK hKU hα hα' l t
    exact ⟨C, fun s => hC (σ s)⟩
  have hd (l t : ModelIndex n) := contDiffOn_and_fderiv_convergence_of_interior_holder
    (f := fun s => parameterScalar ((h (σ s)).chart.metricEntry l t))
    (g := limitEntry G l t) (by norm_num : (0 : ℝ≥0) < 1 / 2)
    (fun s _ hx => ((contDiffOn_parameterScalar
      ((h (σ s)).chart.contMDiff_metricEntry l t)).contDiffAt
        (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
    (fun K hK hKU => hhold K hK hKU (1 / 2) (by norm_num) (by norm_num) l t)
    (fun _ hK hKU => H.entry_convergence hK hKU l t)
  refine ⟨H, fun l t => (hd l t).1, fun K hK hKU l t => (hd l t).2 K hK hKU, ?_, ?_⟩
  · intro K hK hKU α hα hα' l t
    obtain ⟨C, hC⟩ := hhold K hK hKU α hα hα' l t
    exact ⟨C, holderOnWith_of_tendsto (Eventually.of_forall hC) (fun _ hx =>
      ((hd l t).2 K hK hKU).tendsto_at hx)⟩
  · intro K hK hKU α hα hα' l t
    obtain ⟨β, hαβ, hβ⟩ := exists_between hα'
    obtain ⟨C, hC⟩ := hhold K hK hKU β (hα.trans hαβ) hβ l t
    exact tendsto_eHolderSeminormOn_sub_of_uniform hαβ hC ((hd l t).2 K hK hKU)

/-- Native local chart compactness under an invariant two-sided Ricci bound. -/
theorem exists_holder_chartLimit (hr : r ≤ 1)
    (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)) {N : ℝ}
    (hR : ∀ s (z : coordinateBall n r),
      Real.sqrt (normSq0S (g s) (φ s z) 2 (metricRicciAt (g s) (φ s z))) ≤ N) :
    ∃ (σ : ℕ → ℕ) (G : C(coordinateBall n r, MetricCoefficients n)), IsHolderChartLimit h σ G := by
  obtain ⟨σ, G, H⟩ := exists_sobolevChartLimit hr h hR
  exact ⟨σ, G, H.holderChartLimit hr hR⟩

/-- Vanishing invariant Ricci norm yields a weakly Ricci-flat metric
with strong local C¹,α convergence for every α strictly between zero and one. -/
theorem exists_weaklyRicciFlat_holder_chartLimit (hr : r ≤ 1)
    (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hR : ∀ s (z : coordinateBall n r),
      Real.sqrt (normSq0S (g s) (φ s z) 2 (metricRicciAt (g s) (φ s z))) ≤ e s) :
    ∃ (σ : ℕ → ℕ) (G : C(coordinateBall n r, MetricCoefficients n)),
      IsHolderChartLimit h σ G ∧ IsWeaklyRicciFlat G := by
  obtain ⟨B, hB⟩ := he.bddAbove_range
  obtain ⟨σ, G, H, hw⟩ := exists_weaklyRicciFlat_chartLimit hr h he hR
  exact ⟨σ, G, H.holderChartLimit hr (fun s z => (hR s z).trans (hB (mem_range_self s))), hw⟩

end DifferentialGeometry.HarmonicRadius
