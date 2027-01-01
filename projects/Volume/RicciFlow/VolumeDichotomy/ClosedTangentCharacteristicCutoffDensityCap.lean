/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketGrowth

/-! # The actual distinguished-density height on a negative-age band

This bound uses the already calibrated nonnegative potential. It is a height
bound for the distinguished measure in the survival cost, not a Gaussian
estimate or a statement about an arbitrary two-point heat kernel.
-/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The literal distinguished density is uniformly bounded on each positive-age
band. Its numerical height depends only on the original dimension, the same
source Nash limit W, and the age floor, before any point or cutoff is tested. -/
theorem tangent_regular_chart_distinguished_density_le_age_floor {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {W : ℝ} (hW : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V] {δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ interior K.lim.times) (age : δ ≤ 0 - t) (x : V) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    v (t, x.val) ≤ Real.exp (-W) * (4 * Real.pi * δ) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  intro A hI v
  let F (y : V) := -Real.log (v (t, y.val)) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (0 - t)) - W
  have nonneg := (P.tangent_regular_chart_calibrated_potential_growth hε hgood hW hb htimes
    σ hσ K V ht x).1
  change 0 ≤ F x at nonneg
  have formula := P.original_window_calibrated_potential_density_rpow hb htimes σ hσ K ht x.val W
  change v (t, x.val) = Real.exp (-W) *
    (4 * Real.pi * (0 - t)) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-F x) at formula
  have expBound : Real.exp (-F x) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr nonneg)
  have bp : 0 < 4 * Real.pi * δ := mul_pos (mul_pos (by norm_num) Real.pi_pos) hδ
  have bt : 0 < 4 * Real.pi * (0 - t) :=
    bp.trans_le (mul_le_mul_of_nonneg_left age (mul_nonneg (by norm_num) Real.pi_pos.le))
  rw [formula]
  calc
    _ ≤ Real.exp (-W) * (4 * Real.pi * (0 - t)) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left expBound
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos bt _).le)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos bp
        (mul_le_mul_of_nonneg_left age (mul_nonneg (by norm_num) Real.pi_pos.le))
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
          (by norm_num))) (Real.exp_pos _).le

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
