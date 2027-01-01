/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineGlobalMoment

/-! # Strong splitting estimates on every fixed physical interval before the pole -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf

/-- One error tolerance puts the entire given interval inside a unit-scale test. -/
theorem closedStrongLine_exists_band {l r h : ℝ} (hlr : l ≤ r) (hrh : r < h) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, Icc l r ⊆ Icc (splittingStart h ε 1) (splittingEnd h ε 1) := by
  let ε := min (1/2 : ℝ) (min (h-l+1)⁻¹ (h-r))
  have hd : 0 < h-l+1 := by linarith
  have hp : 0 < ε := lt_min (by norm_num) (lt_min (inv_pos.mpr hd) (sub_pos.mpr hrh))
  have hlo : h-l+1 ≤ ε⁻¹ := by
    have hle : ε ≤ (h-l+1)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
    simpa only [inv_inv] using inv_anti₀ hp hle
  have hhi : ε ≤ h-r := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, ⟨hp, (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  apply Icc_subset_Icc
  · simp only [splittingStart, one_pow, mul_one]
    linarith only [hlo]
  · simp only [splittingEnd, one_pow, mul_one]
    linarith only [hhi]

/-- Each fixed strict-past interval lies in the shrinking-defect windows of all
sufficiently late closed coordinates. -/
theorem closedStrongLine_eventually_contains_physical_band {l r h : ℝ} (hlr : l ≤ r) (hrh : r < h)
    {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Icc l r ⊆ Icc (splittingStart h (closedStrongLineAdmissibleDefect δ n) 1)
      (splittingEnd h (closedStrongLineAdmissibleDefect δ n) 1) := by
  obtain ⟨ε, hε, hin⟩ := closedStrongLine_exists_band hlr hrh
  filter_upwards [(closedStrongLineAdmissibleDefect_tendsto hlim).eventually
    (Iio_mem_nhds hε.1)] with n hn
  apply hin.trans (Icc_subset_Icc _ _)
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ (closedStrongLineAdmissibleDefect_pos δ n) hn.le) (sq_nonneg _)) _
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_right hn.le (sq_nonneg _)) _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Uniform weighted square mass on an arbitrary closed strict-past interval
for the same coordinates that carry the two vanishing defect estimates. -/
theorem closedStrongLine_square_mass_on_physical_band
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ l r : ℝ, l ≤ r → r < h → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc l r,
      (∫⁻ x, ENNReal.ofReal (y n 0 t x ^ 2 * K n (p n) h x t)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (g n t)) ≤ ENNReal.ofReal B := by
  intro K hy l r hlr hrh
  obtain ⟨ε, hε, hin⟩ := closedStrongLine_exists_band hlr hrh
  refine ⟨2 * (h - splittingStart h ε 1) + 1, ?_, ?_⟩
  · simp only [splittingStart, one_pow, mul_one, sub_sub_cancel]
    exact add_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hε.1.le)) zero_le_one
  · filter_upwards [closedStrongLine_closed_slice_second_moment_bound hh g hg p hlim y hε hy]
      with n h t ht
    exact h t (hin ht)

end RicciFlow.VolumeDichotomy
