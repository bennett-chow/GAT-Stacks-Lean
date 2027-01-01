/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScaleNormalizedStatic

/-! # Actual outward scale tests from small unit budgets

For `s ≥ 1` and `δ s² ≤ η`, the entire target test band is contained in the
original unit band. The SAME coordinates remain strong splitting coordinates.
The Ricci energy and scalar mean gain exactly `s²`; staticity is asserted in
the explicitly scale-normalized predicate. No equivalence with the printed
unnormalized scalar condition at general radius is asserted.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure

/-- The outward squared-radius budget gives tolerance ordering, start-time
ordering and inclusion of the entire actual target band in the unit band. -/
theorem unit_outward_splitting_band_bounds {T δ η s : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hs : 1 ≤ s) (hbudget : δ * s ^ 2 ≤ η) :
    δ ≤ η ∧ splittingStart T δ 1 ≤ splittingStart T η s ∧
      Icc (splittingStart T η s) (splittingEnd T η s) ⊆
        Icc (splittingStart T δ 1) (splittingEnd T δ 1) := by
  have hsq : (1 : ℝ) ≤ s ^ 2 := by nlinarith only [hs]
  have hδsq : δ ≤ δ * s ^ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq hδ.le
  have hδη : δ ≤ η := hδsq.trans hbudget
  have htime : η⁻¹ * s ^ 2 ≤ δ⁻¹ := by
    have hh : s ^ 2 / η ≤ 1 / δ :=
      (div_le_div_iff₀ hη hδ).mpr (by simpa only [one_mul, mul_comm δ] using hbudget)
    simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using hh
  have hend : δ ≤ η * s ^ 2 := hδη.trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq hη.le)
  have hstart : splittingStart T δ 1 ≤ splittingStart T η s := by
    simpa only [splittingStart, one_pow, mul_one] using sub_le_sub_left htime T
  refine ⟨hδη, hstart, Icc_subset_Icc hstart ?_⟩
  simpa only [splittingEnd, one_pow, mul_one] using sub_le_sub_left hend T

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Small unit Gram budgets control every outward radius satisfying the
explicit squared-radius budget, with all original coordinates and means.
No heat-kernel or Ricci-flow equation is needed for this restriction of tests. -/
theorem IsStrongSplittingMap.enlarge_unit_radius
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T δ η s : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (h : IsStrongSplittingMap g K T δ 1 p y) (hδ : 0 < δ) (hη : 0 < η)
    (hs : 1 ≤ s) (hbudget : δ * s ^ 2 ≤ η) :
    IsStrongSplittingMap g K T η s p y := by
  obtain ⟨hδη, _, hsub⟩ := unit_outward_splitting_band_bounds (T := T) hδ hη hs hbudget
  have hi : s⁻¹ ^ 2 ≤ 1 := by
    have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
    have hsi := inv_anti₀ (by norm_num : (0 : ℝ) < 1) hs
    simpa only [inv_one, one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr hs0.le) hsi 2
  have hcoeff : ENNReal.ofReal (s⁻¹ ^ 2) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hi
  refine ⟨fun i => (h.smooth i).mono (prod_mono hsub Subset.rfl), ?_, ?_, ?_⟩
  · intro i t ht x
    exact (h.heat i t (hsub ht) x).mono hsub
  · intro i j
    have hm : splittingGramError g K T η s p y i j ≤
        ENNReal.ofReal (s⁻¹ ^ 2) * splittingGramError g K T δ 1 p y i j := by
      simp only [splittingGramError, inv_one, one_pow, ENNReal.ofReal_one, one_mul]
      exact mul_le_mul_right (lintegral_mono_set hsub) _
    exact hm.trans ((mul_le_mul' hcoeff (h.gram i j)).trans
      (by simpa only [one_mul] using ENNReal.ofReal_le_ofReal hδη))
  · intro i t ht
    exact h.mean i t (hsub ht)

/-- Literal UNIT staticity controls outward radii in the explicit normalized
profile. The actual scalar mean is multiplied by `s²`, even when negative.
No unscaled general-radius scalar inequality is inferred from normalization. -/
theorem IsAlmostStatic.scaleNormalized_enlarge_unit_radius
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {T δ η s : ℝ} {p : M}
    (h : IsAlmostStatic S K T δ 1 p) (hη : η < 1)
    (hs : 1 ≤ s) (hbudget : δ * s ^ 2 ≤ η) :
    IsScaleNormalizedAlmostStatic S K T η s p := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hη0 : 0 < η := (mul_pos h.epsilon_pos (sq_pos_of_pos hs0)).trans_le hbudget
  obtain ⟨_, hstart, hsub⟩ := unit_outward_splitting_band_bounds (T := T)
    h.epsilon_pos hη0 hs hbudget
  refine ⟨hη0, hη, hs0, (Icc_subset_Icc hstart le_rfl).trans h.time_domain, ?_, ?_, ?_⟩
  · have hm : staticRicciEnergy S.base.metric K T η s p ≤
        ENNReal.ofReal (s ^ 2) * staticRicciEnergy S.base.metric K T δ 1 p := by
      simp only [staticRicciEnergy, one_pow, ENNReal.ofReal_one, one_mul]
      exact mul_le_mul_right (lintegral_mono_set hsub) _
    refine hm.trans ((mul_le_mul_right h.ricci_energy _).trans ?_)
    rw [← ENNReal.ofReal_mul (sq_nonneg s)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [mul_comm δ] using hbudget)
  · intro t ht
    exact (mul_le_mul_of_nonneg_left (h.scalar_upper t (hsub ht)) (sq_nonneg s)).trans
      (by simpa only [mul_comm δ] using hbudget)
  · intro t ht x
    have hh := h.scalar_lower t (hsub ht) x
    simp only [inv_one, one_pow, mul_one] at hh
    have hl : δ ≤ η * s⁻¹ ^ 2 := by
      have hb := (le_div_iff₀ (sq_pos_of_pos hs0)).mpr hbudget
      simpa only [div_eq_mul_inv, inv_pow] using hb
    have hneg : -η * s⁻¹ ^ 2 ≤ -δ := by
      simpa only [neg_mul] using neg_le_neg hl
    exact hneg.trans hh

end RicciFlow.Bamler.Structure
