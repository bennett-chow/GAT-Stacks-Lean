/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostStatic

/-! # Smaller-radius restrictions preserving the original splitting coordinates

The radius adjustment in `Prop_eps_regularity_np2`, arXiv v2, costs only the
explicit squared radius ratio in the tolerance. Both predicates retain the
original flow, kernel and pole; strong splitting retains every coordinate.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

private theorem radius_restriction_bounds {T δ ε r R : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hrR : r ≤ R) (hbudget : δ * R ^ 2 ≤ ε * r ^ 2) :
    δ ≤ ε ∧ Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆
      Icc (splittingStart T δ R) (splittingEnd T δ R) := by
  have hsquares : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
  have hδε : δ ≤ ε := (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).mp
    ((mul_le_mul_of_nonneg_left hsquares hδ.le).trans hbudget)
  refine ⟨hδε, Icc_subset_Icc ?_ (sub_le_sub_left hbudget T)⟩
  exact sub_le_sub_left (mul_le_mul (inv_anti₀ hδ hδε) hsquares
    (sq_nonneg _) (inv_nonneg.mpr hδ.le)) T

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Strong splitting restricts to a smaller radius at the squared ratio cost,
with the SAME coordinates, every exact mean and both endpoint heat equations.
No Ricci equation, kernel law, boundarylessness or positive dimension is needed. -/
theorem IsStrongSplittingMap.restrict_radius
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T δ ε r R : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (h : IsStrongSplittingMap g K T δ R p y) (hδ : 0 < δ)
    (hr : 0 < r) (hrR : r ≤ R) (hbudget : δ * R ^ 2 ≤ ε * r ^ 2) :
    IsStrongSplittingMap g K T ε r p y := by
  have hR : 0 < R := hr.trans_le hrR
  have hsub := (radius_restriction_bounds (T := T) hδ hr hrR hbudget).2
  have hq : (R / r) ^ 2 * δ ≤ ε := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).mp
    calc
      ((R / r) ^ 2 * δ) * r ^ 2 = δ * ((R / r) ^ 2 * r ^ 2) := by ring
      _ = δ * R ^ 2 := by rw [← mul_pow, div_mul_cancel₀ _ hr.ne']
      _ ≤ ε * r ^ 2 := hbudget
  have hc : ENNReal.ofReal (r⁻¹ ^ 2) =
      ENNReal.ofReal ((R / r) ^ 2) * ENNReal.ofReal (R⁻¹ ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    congr 2
    field_simp
  refine ⟨fun i => (h.smooth i).mono (prod_mono hsub Subset.rfl), ?_, ?_, ?_⟩
  · intro i t ht x
    exact (h.heat i t (hsub ht) x).mono hsub
  · intro i j
    calc
      splittingGramError g K T ε r p y i j ≤
          ENNReal.ofReal ((R / r) ^ 2) * splittingGramError g K T δ R p y i j := by
        unfold splittingGramError
        rw [hc, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (lintegral_mono_set hsub) _) _
      _ ≤ ENNReal.ofReal ((R / r) ^ 2) * ENNReal.ofReal δ := mul_le_mul_right (h.gram i j) _
      _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hq
  · intro i t ht
    exact h.mean i t (hsub ht)

/-- Literal almost staticity restricts to a smaller radius under the same
squared-ratio tolerance budget. The unnormalized printed scalar mean is retained. -/
theorem IsAlmostStatic.restrict_radius
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {T δ ε r R : ℝ} {p : M}
    (h : IsAlmostStatic S K T δ R p) (hr : 0 < r) (hrR : r ≤ R)
    (hbudget : δ * R ^ 2 ≤ ε * r ^ 2) (hε : ε < 1) :
    IsAlmostStatic S K T ε r p := by
  obtain ⟨hδε, hsub⟩ := radius_restriction_bounds (T := T) h.epsilon_pos hr hrR hbudget
  have hepos : 0 < ε := h.epsilon_pos.trans_le hδε
  have hsquares : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
  have hstart : splittingStart T δ R ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul (inv_anti₀ h.epsilon_pos hδε) hsquares
      (sq_nonneg _) (inv_nonneg.mpr h.epsilon_pos.le)) T
  refine ⟨hepos, hε, hr, (Icc_subset_Icc hstart le_rfl).trans h.time_domain, ?_, ?_, ?_⟩
  · exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hsquares) (lintegral_mono_set hsub)).trans
      (h.ricci_energy.trans (ENNReal.ofReal_le_ofReal hδε))
  · intro t ht
    exact (h.scalar_upper t (hsub ht)).trans hδε
  · intro t ht x
    have hi : R⁻¹ ^ 2 ≤ r⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr h.radius_pos.le)
      (inv_anti₀ hr hrR) 2
    have hlow : -ε * r⁻¹ ^ 2 ≤ -δ * R⁻¹ ^ 2 := by
      have hh := mul_le_mul hδε hi (sq_nonneg R⁻¹) hepos.le
      nlinarith only [hh]
    exact hlow.trans (h.scalar_lower t (hsub ht) x)

end RicciFlow.Bamler.Structure
