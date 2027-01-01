/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeLineTrace

/-! # Scalar quotient with a positive denominator -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Smooth scalar composition controlled by a density floor.
The estimate includes differences of the highest derivatives. -/
def nativeQuotientSourceContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (β C : ℝ), 0 < β → 0 ≤ C → ∃ D : ℝ, 1 ≤ D ∧
    ∀ (V : Set E) (f G : E → ℝ), IsOpen V → (∀ z ∈ V, β ≤ G z) →
      nativeJetBound V C k f → nativeJetBound V C k G →
      nativeJetBound V D k (fun z => -(2 * f z / G z))

open private jet_prod jet_zero jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- Keep the quotient on a compact set disjoint from the zero
denominator before taking any derivatives. -/
theorem native_quotient_source : nativeQuotientSourceContract := by
  intro E _ _ k β C hβ hc
  let K := Metric.closedBall (0 : ℝ × ℝ) C ∩ {z | β ≤ z.2}
  let Φ := fun z : ℝ × ℝ => -(2 * z.1 / z.2)
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_snd)
  have hs (z) (hz : z ∈ K) : ContDiffAt ℝ ∞ Φ z :=
    ((contDiffAt_const.mul contDiffAt_fst).div contDiffAt_snd (hβ.trans_le hz.2).ne').neg
  obtain ⟨D, _, hD⟩ := native_jet_composition E _ k K Φ C hk hs hc
  refine ⟨max 1 D, le_max_left _ _, ?_⟩
  intro V f G ho hlo hf hg
  have hj := jet_prod ho hf hg
  refine jet_mono (hD V ho _ ?_ hj) (le_max_right _ _)
  intro z hz
  refine ⟨?_, hlo z hz⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (jet_zero hj).2.1 z hz

end DifferentialGeometry.PDE.RicciFlow
end
