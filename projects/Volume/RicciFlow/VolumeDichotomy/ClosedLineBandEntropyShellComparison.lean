/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # From the slice cutoff flux to equality of the band entropies

Bamler III, equation `eq_fsetaefs`. The earlier-time band has ordinary
Lebesgue measure. Its slices can have different shell volumes, and the
derivative of the slice pairing only needs a common bound along the
compact pole trajectory for almost every earlier time.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- A slice derivative estimate controls the change in the time-integrated
pairing on a fixed compact pole-parameter interval. -/
theorem closedLine_time_band_pairing_change_le
    {a b t₀ t₁ : ℝ} (hab : a ≤ b) (P : ℝ → ℝ → ℝ) (cost : ℝ → ℝ)
    (ha : IntegrableOn (fun t => P t a) (Icc t₀ t₁))
    (hb : IntegrableOn (fun t => P t b) (Icc t₀ t₁))
    (hc : IntegrableOn cost (Icc t₀ t₁))
    (hvariation : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ q ∈ Icc a b,
      ∃ v : ℝ, HasDerivAt (P t) v q ∧ |v| ≤ cost t) :
    |(∫ t in Icc t₀ t₁, P t b) - ∫ t in Icc t₀ t₁, P t a| ≤
      (∫ t in Icc t₀ t₁, cost t) * (b-a) := by
  rw [← integral_sub hb ha, ← Real.norm_eq_abs, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hc.mul_const (b-a))
  filter_upwards [hvariation] with t ht
  have derivBound (q : ℝ) (hq : q ∈ Icc a b) :
      HasDerivAt (P t) (deriv (P t) q) q ∧ ‖deriv (P t) q‖ ≤ cost t := by
    obtain ⟨v,hv,hvc⟩ := ht q hq
    simpa only [hv.deriv,Real.norm_eq_abs] using And.intro hv hvc
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (fun q hq => (derivBound q hq).1.hasDerivWithinAt)
    (fun q hq => (derivBound q (Ico_subset_Icc_self hq)).2) b (right_mem_Icc.mpr hab)

/-- An ordinary spacetime shell bound of order `r³` pays for a derivative
of order `1/r` throughout a bounded pole-parameter interval. Endpoint
limits are taken for the actual truncated pairings on the same band. -/
theorem closedLine_band_entropy_equal_of_ordinary_shell
    {a b t₀ t₁ : ℝ} (hab : a ≤ b) (P : ℕ → ℝ → ℝ → ℝ) (shell : ℕ → ℝ → ℝ)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (h₀ : Tendsto r atTop (𝓝 0))
    {C V A B : ℝ} (hC : 0 ≤ C)
    (hend : ∀ n, IntegrableOn (fun t => P n t a) (Icc t₀ t₁) ∧
      IntegrableOn (fun t => P n t b) (Icc t₀ t₁))
    (hvol : ∀ᶠ n in atTop, IntegrableOn (shell n) (Icc t₀ t₁) ∧
      (∫ t in Icc t₀ t₁, shell n t) ≤ V * (r n) ^ 3)
    (hflux : ∀ᶠ n in atTop, ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ∀ q ∈ Icc a b,
      ∃ v : ℝ, HasDerivAt (P n t) v q ∧ |v| ≤ (C / r n) * shell n t)
    (ha : Tendsto (fun n => ∫ t in Icc t₀ t₁, P n t a) atTop (𝓝 A))
    (hb : Tendsto (fun n => ∫ t in Icc t₀ t₁, P n t b) atTop (𝓝 B)) : A = B := by
  have bound : ∀ᶠ n in atTop,
      |(∫ t in Icc t₀ t₁, P n t b) - ∫ t in Icc t₀ t₁, P n t a| ≤
        C * V * (r n) ^ 2 * (b-a) := by
    filter_upwards [hvol,hflux] with n hV hd
    have est := closedLine_time_band_pairing_change_le hab (P n) _ (hend n).1 (hend n).2
      (hV.1.const_mul (C/r n)) hd
    rw [integral_const_mul] at est
    refine est.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hV.2 (div_nonneg hC (hr n).le)) (sub_nonneg.mpr hab)).trans_eq ?_)
    field_simp [(hr n).ne']
  have hz : Tendsto (fun n => C * V * (r n) ^ 2 * (b-a)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C*V)).mul (h₀.pow 2)).mul_const (b-a)
  have hle := le_of_tendsto_of_tendsto (hb.sub ha).abs hz bound
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hle)).symm

end RicciFlow.VolumeDichotomy
