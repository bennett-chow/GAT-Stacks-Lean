/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.CappedInverseRegularity
import RicciFlow.Analysis.Euclidean.RadialExceptionalValues
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp

/-! # Regular-value substitution for the actual capped inverse energy -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open scoped NNReal
namespace RicciFlow.Analysis.Rearrangement

/-- Weighted inverse energy on an arbitrary open regular-value set transforms
by the exact reciprocal derivative of the original radius. -/
theorem integral_inverse_energy_image {r r' : ℝ → ℝ} {M : ℝ} {c : ℝ≥0}
    (hM : 0 ≤ M) (hc : 0 < c) (hr : AntitoneOn r (Icc 0 M))
    (hgap : ∀ a ∈ Ioo 0 M, ∀ b ∈ Ioo 0 M, a < b →
      (c : ℝ) * (b - a) ≤ r a - r b)
    {G : Set ℝ} (hG : IsOpen G) (hGI : G ⊆ Ioo 0 M)
    (hder : ∀ s ∈ G, HasDerivAt r (r' s) s)
    (hne : ∀ s ∈ G, r' s ≠ 0) (w : ℝ → ℝ) :
    (∫ ρ in r '' G, w ρ * deriv (cappedAntitoneInverse r M) ρ ^ 2) =
      ∫ s in G, w (r s) / (-r' s) := by
  rw [integral_image_eq_integral_deriv_smul_of_antitoneOn hG.measurableSet
    (fun s hs => (hder s hs).hasDerivWithinAt) (hr.mono (hGI.trans Ioo_subset_Icc_self))]
  apply setIntegral_congr_fun hG.measurableSet
  intro s hs
  change -r' s * (w (r s) * deriv (cappedAntitoneInverse r M) (r s) ^ 2) = _
  rw [(hasDerivAt_cappedAntitoneInverse hM hc hr hgap hG hGI hder hs (hne s hs)).deriv]
  field_simp

/-- The same substitution preserves integrability, so finiteness of the radial
energy also proves finiteness of its reciprocal-derivative representation. -/
theorem integrableOn_inverse_energy_image_iff {r r' : ℝ → ℝ} {M : ℝ} {c : ℝ≥0}
    (hM : 0 ≤ M) (hc : 0 < c) (hr : AntitoneOn r (Icc 0 M))
    (hgap : ∀ a ∈ Ioo 0 M, ∀ b ∈ Ioo 0 M, a < b →
      (c : ℝ) * (b - a) ≤ r a - r b)
    {G : Set ℝ} (hG : IsOpen G) (hGI : G ⊆ Ioo 0 M)
    (hder : ∀ s ∈ G, HasDerivAt r (r' s) s)
    (hne : ∀ s ∈ G, r' s ≠ 0) (w : ℝ → ℝ) :
    IntegrableOn (fun ρ => w ρ * deriv (cappedAntitoneInverse r M) ρ ^ 2) (r '' G) ↔
      IntegrableOn (fun s => w (r s) / (-r' s)) G := by
  rw [integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn hG.measurableSet
    (fun s hs => (hder s hs).hasDerivWithinAt) (hr.mono (hGI.trans Ioo_subset_Icc_self))]
  apply integrable_congr
  filter_upwards [ae_restrict_mem hG.measurableSet] with s hs
  change -r' s * (w (r s) * deriv (cappedAntitoneInverse r M) (r s) ^ 2) = _
  rw [(hasDerivAt_cappedAntitoneInverse hM hc hr hgap hG hGI hder hs (hne s hs)).deriv]
  field_simp

/-- Removing exceptional values containing both endpoints leaves precisely the
positive radii in the image of the regular-value set. -/
theorem image_radius_compl_exceptional {r : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hr : StrictAntiOn r (Icc 0 M))
    {N : Set ℝ} (hzero : 0 ∈ N) (hcap : M ∈ N)
    (hc : ∀ s ∈ Ioo 0 M \ N, ContinuousAt r s)
    (hpos : ∀ s ∈ Ioo 0 M, 0 < r s) :
    r '' (Ioo 0 M \ N) =
      Ioi (0 : ℝ) ∩ {ρ | cappedAntitoneInverse r M ρ ∉ N} := by
  rw [image_radius_eq_preimage_cappedAntitoneInverse hr sdiff_subset hc]
  ext ρ
  constructor
  · intro hρ
    have hi := radius_apply_cappedAntitoneInverse hr.antitoneOn hρ.1 (hc _ hρ)
    exact ⟨hi ▸ hpos _ hρ.1, hρ.2⟩
  · intro hρ
    have hlow := cappedAntitoneInverse_nonneg r hM ρ
    have hupp := cappedAntitoneInverse_le r hM ρ
    have hn : cappedAntitoneInverse r M ρ ∉ N := hρ.2
    exact ⟨⟨lt_of_le_of_ne hlow (fun h => hn (h ▸ hzero)),
      lt_of_le_of_ne hupp (fun h => hn (h.symm ▸ hcap))⟩, hn⟩

end RicciFlow.Analysis.Rearrangement
