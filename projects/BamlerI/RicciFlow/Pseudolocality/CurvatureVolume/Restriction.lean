/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.Statements

/-!
# Duration and scale restrictions for the exact curvature-volume estimate

These laws retain the same initial radius and the included terminal slice.
The zero-duration case follows directly from initial curvature control.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → SmoothRiemannianMetric I M} {p : M} {t₀ T T' r ε ε' : ℝ}

/-- Shortening the available duration never changes the initial radius. -/
theorem CurvatureVolumeEstimate.mono_duration
    (h : CurvatureVolumeEstimate g p t₀ T r ε) (hT : T' ≤ T) :
    CurvatureVolumeEstimate g p t₀ T' r ε := by
  intro t ht x hx
  exact h t ⟨ht.1, ht.2.trans (add_le_add le_rfl (min_le_min_right _ hT))⟩ x hx

/-- A justified decrease in the universal constant shortens time and space
and weakens the inverse-square bound in the required directions. -/
theorem CurvatureVolumeEstimate.mono_scale
    (h : CurvatureVolumeEstimate g p t₀ T r ε)
    (hr : 0 < r) (hε' : 0 < ε') (hle : ε' ≤ ε) :
    CurvatureVolumeEstimate g p t₀ T r ε' := by
  have hsmall : 0 < ε' * r := mul_pos hε' hr
  have hrad : ε' * r ≤ ε * r := mul_le_mul_of_nonneg_right hle hr.le
  have hsq : (ε' * r) ^ 2 ≤ (ε * r) ^ 2 := by nlinarith
  intro t ht x hx
  have ht' : t ∈ Icc t₀ (t₀ + min T ((ε * r) ^ 2)) :=
    ⟨ht.1, ht.2.trans (add_le_add le_rfl (min_le_min_left _ hsq))⟩
  have hx' : x ∈ riemannianBallOf (g t) p (ε * r) :=
    lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal hrad)
  exact (h t ht' x hx').trans (one_div_le_one_div_of_le (sq_pos_of_pos hsmall) hsq)

/-- The initial slice is controlled even when no positive duration is available. -/
theorem curvatureVolumeEstimate_zero_of_initial_bound
    (hr : 0 < r) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hinit : ∀ x ∈ riemannianBallOf (g t₀) p r, curvatureNorm (g t₀) x ≤ 1 / r ^ 2) :
    CurvatureVolumeEstimate g p t₀ 0 r ε := by
  intro t ht x hx
  have ht₀ : t = t₀ := by
    have hh := ht.2
    rw [min_eq_left (sq_nonneg (ε * r)), add_zero] at hh
    exact le_antisymm hh ht.1
  subst t
  have hrad : ε * r ≤ r := by nlinarith
  have hx' : x ∈ riemannianBallOf (g t₀) p r :=
    lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal hrad)
  have hsq : (ε * r) ^ 2 ≤ r ^ 2 := by nlinarith [mul_pos hε hr]
  exact (hinit x hx').trans
    (one_div_le_one_div_of_le (sq_pos_of_pos (mul_pos hε hr)) hsq)

end RicciFlow.Pseudolocality
