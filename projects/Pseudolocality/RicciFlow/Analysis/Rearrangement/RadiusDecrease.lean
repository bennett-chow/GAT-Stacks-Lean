/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Rearrangement.DistributionDerivative
import RicciFlow.Analysis.Rearrangement.Canonical
import RicciFlow.Analysis.Rearrangement.IsoperimetricFactor
import RicciFlow.Analysis.Calculus.MonotoneVariation

/-! # Quantitative actual-radius decrease from regular volume derivatives -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter
open scoped NNReal
namespace RicciFlow.Analysis.Rearrangement

/-- A lower bound for the actual superlevel volume decrease, in its exact
Euclidean surface normalization, gives the radius derivative bound. -/
theorem neg_deriv_distributionRadius_lower_bound {X : Type*} [MeasurableSpace X]
    {n : ℕ} (hn : 0 < n) (μ : Measure X) (u : X → ℝ) {s F' c : ℝ}
    (hF : HasDerivAt (fun t => μ.real {x | t < u x}) F' s)
    (hpos : 0 < μ.real {x | s < u x})
    (hbound : c * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
      distributionRadius n μ u s ^ (n - 1)) ≤ -F') :
    c ≤ -deriv (distributionRadius n μ u) s := by
  rw [(hasDerivAt_distributionRadius hn μ u hF hpos).deriv, ← neg_div]
  have hrpos : 0 < distributionRadius n μ u s :=
    Real.rpow_pos_of_pos (div_pos hpos (real_unitBall_volume_pos n)) _
  exact (le_div_iff₀ (mul_pos (mul_pos (Nat.cast_pos.mpr hn)
    (real_unitBall_volume_pos n)) (pow_pos hrpos _))).mpr hbound

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

/-- Integrating the almost-everywhere actual volume-derivative estimate gives
total radius decrease. Jumps and singular variation are retained; absolute
continuity of the distribution is not assumed. -/
theorem distributionRadius_decrease_of_ae_volume_derivative {n : ℕ} (hn : 0 < n)
    {u : X → ℝ} (hu : HasCompactSupport u) {M c : ℝ} {F' : ℝ → ℝ}
    (hF : ∀ᵐ s ∂volume.restrict (Ioo 0 M),
      HasDerivAt (fun t => μ.real {x | t < u x}) (F' s) s ∧
      0 < μ.real {x | s < u x} ∧
      c * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        distributionRadius n μ u s ^ (n - 1)) ≤ -F' s)
    {a b : ℝ} (ha : a ∈ Ioo 0 M) (hb : b ∈ Ioo 0 M) (hab : a ≤ b) :
    c * (b - a) ≤ distributionRadius n μ u a - distributionRadius n μ u b := by
  apply antitoneOn_decrease_of_ae_neg_deriv_lower_bound hab
    ((antitoneOn_distributionRadius μ n hu).mono (fun s hs => ha.1.le.trans hs.1))
  have hsub : Ioo a b ⊆ Ioo 0 M := fun s hs => ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hF] with s hs
  exact neg_deriv_distributionRadius_lower_bound hn μ u hs.1 hs.2.1 hs.2.2

/-- The same actual distribution derivative estimate supplies the global
Lipschitz bound for the prescribed canonical rearrangement. -/
theorem lipschitzWith_decreasingRearrangement_of_ae_volume_derivative
    {n : ℕ} (hn : 0 < n) {u : X → ℝ} (hu : HasCompactSupport u)
    {M : ℝ} (hM : 0 ≤ M) {c : ℝ≥0} (hc : 0 < c) {F' : ℝ → ℝ}
    (hF : ∀ᵐ s ∂volume.restrict (Ioo 0 M),
      HasDerivAt (fun t => μ.real {x | t < u x}) (F' s) s ∧
      0 < μ.real {x | s < u x} ∧
      (c : ℝ) * ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        distributionRadius n μ u s ^ (n - 1)) ≤ -F' s) :
    LipschitzWith c⁻¹ (decreasingRearrangement n μ u M) := by
  apply lipschitzWith_decreasingRearrangement μ n hu hM hc
  intro a ha b hb hab
  exact distributionRadius_decrease_of_ae_volume_derivative μ hn hu hF ha hb hab.le

/-- The isoperimetric power inequality and coarea gradient-bound consequence
combine with exact normalization to give the prescribed radius decrease
coefficient. These levelwise geometric inputs remain explicit. -/
theorem distributionRadius_decrease_of_isoperimetry_coarea {n : ℕ} (hn : 0 < n)
    {u : X → ℝ} (hu : HasCompactSupport u) {M I L : ℝ}
    (hI : 0 < I) (hL : 0 < L) {A F' : ℝ → ℝ}
    (hlevel : ∀ᵐ s ∂volume.restrict (Ioo 0 M),
      HasDerivAt (fun t => μ.real {x | t < u x}) (F' s) s ∧
      0 < μ.real {x | s < u x} ∧ 0 ≤ A s ∧
      I * μ.real {x | s < u x} ^ (n - 1) ≤ A s ^ n ∧ A s ≤ L * (-F' s))
    {a b : ℝ} (ha : a ∈ Ioo 0 M) (hb : b ∈ Ioo 0 M) (hab : a ≤ b) :
    (isoperimetricFactor n I / L) * (b - a) ≤
      distributionRadius n μ u a - distributionRadius n μ u b := by
  apply distributionRadius_decrease_of_ae_volume_derivative μ hn hu (F' := F') ?_ ha hb hab
  filter_upwards [hlevel] with s hs
  refine ⟨hs.1, hs.2.1, ?_⟩
  have hi := isoperimetricFactor_mul_surfaceFactor_le hn μ u s hI hs.2.2.1 hs.2.2.2.1
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hL).mpr
  exact hi.trans (by simpa only [mul_comm] using hs.2.2.2.2)

/-- The same isoperimetric/coarea data give the global inverse Lipschitz
constant, keeping the actual canonical rearrangement through the consumer. -/
theorem lipschitzWith_decreasingRearrangement_of_isoperimetry_coarea
    {n : ℕ} (hn : 0 < n) {u : X → ℝ} (hu : HasCompactSupport u)
    {M I L : ℝ} (hM : 0 ≤ M) (hI : 0 < I) (hL : 0 < L) {A F' : ℝ → ℝ}
    (hlevel : ∀ᵐ s ∂volume.restrict (Ioo 0 M),
      HasDerivAt (fun t => μ.real {x | t < u x}) (F' s) s ∧
      0 < μ.real {x | s < u x} ∧ 0 ≤ A s ∧
      I * μ.real {x | s < u x} ^ (n - 1) ≤ A s ^ n ∧ A s ≤ L * (-F' s)) :
    LipschitzWith (Real.toNNReal (isoperimetricFactor n I / L))⁻¹
      (decreasingRearrangement n μ u M) := by
  have hpos : 0 < isoperimetricFactor n I / L := div_pos (isoperimetricFactor_pos hn hI) hL
  apply lipschitzWith_decreasingRearrangement μ n hu hM (Real.toNNReal_pos.mpr hpos)
  intro a ha b hb hab
  rw [Real.coe_toNNReal _ hpos.le]
  exact distributionRadius_decrease_of_isoperimetry_coarea μ hn hu hI hL hlevel ha hb hab.le

end RicciFlow.Analysis.Rearrangement
