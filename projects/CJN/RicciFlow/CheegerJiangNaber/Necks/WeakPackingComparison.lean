/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.PackingComparison
import RicciFlow.MeasureTheory.Measure.WeakBallGrowth

/-! A direct weak-limit comparison with the actual neck packing measure.
Common ambient realization, weak convergence, vanishing cutoff radii at
zero-radius centers, support and positive-atom bounds remain explicit inputs.
No rectifiability-to-Minkowski implication is used. -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace CheegerJiangNaber.NeckGeometry
variable {X ι : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X} {L : Filter ι} [NeBot L]

/-- The zero-radius weak-growth comparison and the actual positive-atom bounds
combine into a packing-measure comparison. The dimensional normalization loss
is recorded in `hCA`. Producing the geometric approximation witnesses remains
separate from this measure-theoretic implication. -/
theorem weakLimit_le_packing (N : NeckGeometry n k δ η p)
    {ν : FiniteMeasure X} {νs : ι → FiniteMeasure X} (hν : Tendsto νs L (𝓝 ν))
    (A C : ℝ≥0) (hC : 0 < C) (hCA : C ≤ A * hausdorffVolumeNormalization k)
    {R : ℝ} (hR : 0 < R) (hsupport : (ν : Measure X) N.centersᶜ = 0)
    (hzero : ∀ x ∈ zeroRadiusCenters N.centers N.radius,
      ∃ (xs : ι → X) (rs : ι → ℝ), Tendsto xs L (𝓝 x) ∧ Tendsto rs L (𝓝 0) ∧
        ∀ i, ∀ s : ℝ, 0 < s → rs i ≤ s → s ≤ R →
          (νs i : Measure X) (ball (xs i) s) ≤
            (C : ℝ≥0∞) * ENNReal.ofReal s ^ k)
    (hatom : ∀ x : PositiveRadiusCenter N.centers N.radius,
      (ν : Measure X) {(x.1 : X)} ≤ (A : ℝ≥0∞) * (N.radius x.1 : ℝ≥0∞) ^ k) :
    (ν : Measure X) ≤ (A : ℝ≥0∞) • neckPackingMeasure k N.centers N.radius := by
  apply N.measure_le_packing_of_zero_and_atoms (ν : Measure X) A hsupport ?_ hatom
  have hz := FiniteMeasure.restrict_le_hausdorffMeasure_of_tendsto_ball_bounds hν k
    N.measurable_zeroRadiusCenters C hC hR hzero
  apply hz.trans
  apply Measure.le_iff.mpr
  intro S hS
  simp only [Measure.smul_apply, Measure.restrict_apply hS, normalizedHausdorffMeasure]
  change (C : ℝ≥0∞) * μH[(k : ℝ)] (S ∩ zeroRadiusCenters N.centers N.radius) ≤
    (A : ℝ≥0∞) * ((hausdorffVolumeNormalization k : ℝ≥0∞) *
      μH[(k : ℝ)] (S ∩ zeroRadiusCenters N.centers N.radius))
  rw [← mul_assoc]
  gcongr
  exact_mod_cast hCA

end CheegerJiangNaber.NeckGeometry
