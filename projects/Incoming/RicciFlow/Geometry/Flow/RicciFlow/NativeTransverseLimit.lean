/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCenteredHeatPath

/-! # Fixed-pole limit of the transverse path errors -/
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

/-- The action is taken at a fixed pole before composing with the lags.
The lower bound comes from one longitudinal witness at that pole. -/
def nativeTransverseLimitContract : Prop :=
  ∀ (T : ℝ) (lam m d : ℕ → ℝ) (A : ℝ → ℝ),
    Tendsto lam atTop (𝓝 0) → (∀ i, 0 < lam i) →
    Tendsto d atTop (𝓝 1) → (∀ i, d i ^ 2 ≤ m i ∧ m i ≤ 1) →
    Tendsto (fun r => r * ∫ t in Ioc (T - 3 / 4 * r) (T - 1 / 2 * r), A t)
      (𝓝[>] 0) (𝓝 0) →
    Tendsto (fun i => 4 * lam i + 168 * (1 - m i +
      Real.sqrt (lam i * ∫ t in Ioc (T - 3 * lam i / 4) (T - lam i / 2), A t)))
      atTop (𝓝 0)

/-- Compose the one-sided action limit with the prescribed positive lags.
Squeezing the actual energy avoids any choice of a rate for its deficit. -/
theorem native_transverse_limit : nativeTransverseLimitContract := by
  intro T lam m d A hl hp hd hm ha
  have hright : Tendsto lam atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall hp⟩
  have hsq : Tendsto (fun i => d i ^ 2) atTop (𝓝 1) := by
    simpa only [one_pow] using hd.pow 2
  have hm' : Tendsto m atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hsq tendsto_const_nhds
      (fun i => (hm i).1) (fun i => (hm i).2)
  have hw : Tendsto (fun i =>
      lam i * ∫ t in Ioc (T - 3 * lam i / 4) (T - lam i / 2), A t) atTop (𝓝 0) := by
    refine (ha.comp hright).congr' (Eventually.of_forall fun i => ?_)
    simp only [Function.comp_apply, show 3 / 4 * lam i = 3 * lam i / 4 by ring,
      show 1 / 2 * lam i = lam i / 2 by ring]
  simpa only [mul_zero, sub_self, Real.sqrt_zero, add_zero] using
    (hl.const_mul 4).add (((hm'.const_sub 1).add hw.sqrt).const_mul 168)

end DifferentialGeometry.PDE.RicciFlow
end
