/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.CheegerEnergy

/-!
# Actual energies of a Lipschitz recovery sequence

Lower semicontinuity and the raw-energy upper bound show that exact Lipschitz
recovery also recovers the Cheeger energies of the approximating scalar classes.
This includes infinite limiting energy and needs no measurability of open sets.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Exact raw Lipschitz recovery also recovers the actual Cheeger energies of
its scalar classes. The limiting energy may be infinite. -/
theorem tendsto_cheegerEnergy_of_lipschitz_recovery {μ : Measure X}
    (f : ℕ → X →ᵇ ℝ) (K : ℕ → ℝ≥0) (hK : ∀ n, LipschitzWith (K n) (f n))
    (hf : ∀ n, MemLp (f n) 2 μ) {u : Lp ℝ 2 μ}
    (hlim : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u))
    (hE : Tendsto (fun n => lipschitzPreEnergy μ (f n)) atTop (𝓝 (cheegerEnergy μ u))) :
    Tendsto (fun n => cheegerEnergy μ ((hf n).toLp (f n))) atTop
      (𝓝 (cheegerEnergy μ u)) := by
  refine tendsto_of_le_liminf_of_limsup_le (cheegerEnergy_le_liminf hlim) ?_
    (by isBoundedDefault) (by isBoundedDefault)
  exact (limsup_le_limsup (Eventually.of_forall fun n =>
    cheegerEnergy_le_lipschitzPreEnergy (f n) (hK n) (hf n))).trans hE.limsup_eq.le
end MeasureTheory
