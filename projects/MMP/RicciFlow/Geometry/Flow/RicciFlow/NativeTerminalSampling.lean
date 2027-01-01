/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTransverseLimit

/-! # Arbitrary sampling within the terminal windows -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- Every choice in the prescribed windows gives a strictly decreasing lag,
samples the quarter-lag estimate and preserves longitudinal energy. -/
def nativeTerminalSamplingContract : Prop :=
  ∀ (T : ℝ) (r lam d : ℕ → ℝ) (E₀ : ℕ → ℝ → ℝ),
    Tendsto lam atTop (𝓝 0) → Tendsto d atTop (𝓝 1) →
    (∀ i, 0 < lam i ∧ lam i < (T - r i) / 4 ∧ lam (i + 1) < lam i / 4) →
    (∀ i, ∀ t ∈ Ioo (r i) T, d i ^ 2 ≤ E₀ i t ∧ E₀ i t ≤ 1) →
    ∀ q : ℕ → ℝ, (∀ i, q i ∈ Icc (lam i / 32) (lam i / 16)) →
      StrictAnti q ∧ Tendsto q atTop (𝓝[>] 0) ∧
      (∀ i, T - q i ∈ Ioo (r i) T ∩ Ico (T - lam i / 4) T) ∧
      Tendsto (fun i => E₀ i (T - q i)) atTop (𝓝 1)

/-- The gap between consecutive windows gives strict decrease even at
their opposite endpoints. No clock has to be discarded for this limit. -/
theorem native_terminal_sampling : nativeTerminalSamplingContract := by
  intro T r lam d E₀ hl hd hrs he q hq
  have hpos (i) : 0 < q i := by linarith only [(hrs i).1, (hq i).1]
  have htime (i) : T - q i ∈ Ioo (r i) T ∩ Ico (T - lam i / 4) T := by
    have ht : T - q i < T := sub_lt_self T (hpos i)
    exact ⟨⟨by linarith only [(hq i).2, (hrs i).1, (hrs i).2.1], ht⟩,
      ⟨by linarith only [(hq i).2, (hrs i).1], ht⟩⟩
  refine ⟨strictAnti_nat_of_succ_lt ?_, tendsto_nhdsWithin_iff.mpr
    ⟨?_, Eventually.of_forall hpos⟩, htime, ?_⟩
  · intro i
    linarith only [(hq (i + 1)).2, (hrs i).2.2, (hq i).1, (hrs i).1]
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun i => (hpos i).le) (fun i => by linarith only [(hq i).2, (hrs i).1])
  · have hsq : Tendsto (fun i => d i ^ 2) atTop (𝓝 1) := by
      simpa only [one_pow] using hd.pow 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsq tendsto_const_nhds
      (fun i => (he i _ (htime i).1).1) (fun i => (he i _ (htime i).1).2)

end DifferentialGeometry.PDE.RicciFlow
end
