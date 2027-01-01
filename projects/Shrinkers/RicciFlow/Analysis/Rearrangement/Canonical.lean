/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Rearrangement.RadialInverse
import RicciFlow.Analysis.Rearrangement.DistributionRadius

/-! # Canonical spherical rearrangement and its exact positive superlevels -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open scoped NNReal
namespace RicciFlow.Analysis.Rearrangement

/-- The fixed radial supremum inverse of the actual strict-superlevel radius.
The cap M is an upper bound for the input in the geometric applications. -/
def decreasingRearrangement {X : Type*} [MeasurableSpace X] (n : ℕ)
    (μ : Measure X) (u : X → ℝ) (M : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  radialCappedInverse (distributionRadius n μ u) M

/-- The canonical function takes values in the cap interval. -/
theorem decreasingRearrangement_mem_Icc {X : Type*} [MeasurableSpace X] (n : ℕ)
    (μ : Measure X) (u : X → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) : decreasingRearrangement n μ u M x ∈ Icc 0 M :=
  radialCappedInverse_mem_Icc _ hM x

/-- The fixed supremum inverse is measurable without assuming continuity or
strict decrease of the original radius profile. -/
theorem measurable_decreasingRearrangement {X : Type*} [MeasurableSpace X] (n : ℕ)
    (μ : Measure X) (u : X → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    Measurable (decreasingRearrangement n μ u M) :=
  (cappedAntitoneInverse_antitone (distributionRadius n μ u) hM).measurable.comp
    continuous_norm.measurable

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

omit [BorelSpace X] in
/-- The canonical rearrangement has actual compact Euclidean support. -/
theorem hasCompactSupport_decreasingRearrangement (n : ℕ) {u : X → ℝ}
    (hc : HasCompactSupport u) {M : ℝ} (hM : 0 ≤ M) :
    HasCompactSupport (decreasingRearrangement n μ u M) :=
  hasCompactSupport_radialCappedInverse hM
    ((antitoneOn_distributionRadius μ n hc).mono Icc_subset_Ici_self)

omit [BorelSpace X] in
/-- The required decrease of the actual distribution radius supplies the
canonical rearrangement's Lipschitz bound. The geometric proof of that
decrease is a separate isoperimetric/coarea obligation. -/
theorem lipschitzWith_decreasingRearrangement (n : ℕ) {u : X → ℝ}
    (hu : HasCompactSupport u) {M : ℝ} (hM : 0 ≤ M) {c : ℝ≥0} (hc : 0 < c)
    (hgap : ∀ a ∈ Ioo 0 M, ∀ b ∈ Ioo 0 M, a < b →
      (c : ℝ) * (b - a) ≤ distributionRadius n μ u a - distributionRadius n μ u b) :
    LipschitzWith c⁻¹ (decreasingRearrangement n μ u M) :=
  lipschitzWith_radialCappedInverse hM hc
    ((antitoneOn_distributionRadius μ n hu).mono Icc_subset_Ici_self) hgap

/-- Every nonnegative strict superlevel of the canonical rearrangement is
exactly the ball of the actual distribution radius, including levels at or
above the cap and the zero-input case. -/
theorem superlevel_decreasingRearrangement {n : ℕ} (hn : 0 < n) {u : X → ℝ}
    (hu : Continuous u) (hc : HasCompactSupport u) {M : ℝ} (hM : 0 ≤ M)
    (hupper : ∀ x, u x ≤ M) {s : ℝ} (hs : 0 ≤ s) :
    {x : EuclideanSpace ℝ (Fin n) | s < decreasingRearrangement n μ u M x} =
      ball 0 (distributionRadius n μ u s) := by
  by_cases hsm : s < M
  · exact superlevel_radialCappedInverse ⟨hs, hsm⟩
      ((antitoneOn_distributionRadius μ n hc).mono Icc_subset_Ici_self)
      ((continuousWithinAt_distributionRadius μ n hu hc hs).mono Ioi_subset_Ici_self)
  · have hms : M ≤ s := le_of_not_gt hsm
    have he : {x : EuclideanSpace ℝ (Fin n) |
        s < decreasingRearrangement n μ u M x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact not_lt_of_ge ((decreasingRearrangement_mem_Icc n μ u hM x).2.trans hms)
    rw [he, distributionRadius_eq_zero_of_forall_le hn μ (fun x => (hupper x).trans hms)]
    simp

/-- Exact positive-superlevel equimeasurability for the specified canonical
function. This does not discard atoms or plateau values from the distribution. -/
theorem measure_superlevel_decreasingRearrangement {n : ℕ} (hn : 0 < n) {u : X → ℝ}
    (hu : Continuous u) (hc : HasCompactSupport u) {M : ℝ} (hM : 0 ≤ M)
    (hupper : ∀ x, u x ≤ M) {s : ℝ} (hs : 0 ≤ s) :
    volume {x : EuclideanSpace ℝ (Fin n) | s < decreasingRearrangement n μ u M x} =
      μ {x | s < u x} := by
  rw [superlevel_decreasingRearrangement μ hn hu hc hM hupper hs]
  exact volume_ball_distributionRadius μ hn hc hs

end RicciFlow.Analysis.Rearrangement
