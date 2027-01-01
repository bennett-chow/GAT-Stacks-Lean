/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.SlowDiagonal
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A slow diagonal for actual finite-measure recovery laws. Probability
normalization supplies a compatible metric at the nonzero row and final
limits, while the original finite masses are tracked separately. The original
source indices and an arbitrary countable eventual requirement are retained. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace RicciFlow.Analysis.Estimates

/-- A slow diagonal preserves a countable eventual requirement and weak finite
measure convergence. Nonzero row and final limits permit probability normalization. -/
theorem exists_slow_diagonal_finiteMeasure
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [Nonempty Z]
    (α : ℕ → ℕ → FiniteMeasure Z) (β : ℕ → FiniteMeasure Z) (γ : FiniteMeasure Z)
    (hβ : ∀ j, β j ≠ 0) (hγ : γ ≠ 0)
    (hrow : ∀ j, Tendsto (α j) atTop (𝓝 (β j))) (hout : Tendsto β atTop (𝓝 γ))
    {p : ℕ → ℕ → Prop} (hp : ∀ j, ∀ᶠ n in atTop, p j n) :
    ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧
      (∀ᶠ n in atTop, p (k n) n) ∧ Tendsto (fun n => α (k n) n) atTop (𝓝 γ) := by
  let : MetricSpace (ProbabilityMeasure Z) := TopologicalSpace.metrizableSpaceMetric _
  let η : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hη (j : ℕ) : 0 < η j := by dsimp only [η]; positivity
  have hηlim : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hnorm (j : ℕ) : Tendsto (fun n => (α j n).normalize) atTop (𝓝 (β j).normalize) :=
    FiniteMeasure.tendsto_normalize_of_tendsto (hrow j) (hβ j)
  have hprop (j : ℕ) : ∀ᶠ n in atTop,
      p j n ∧ dist (α j n).normalize (β j).normalize ≤ η j ∧
        dist (α j n).mass (β j).mass ≤ η j := by
    filter_upwards [hp j, Metric.tendsto_nhds.mp (hnorm j) (η j) (hη j),
      Metric.tendsto_nhds.mp (hrow j).mass (η j) (hη j)] with n hn ha hb
    exact ⟨hn, ha.le, hb.le⟩
  obtain ⟨k, hk, hktop, hkp⟩ := Filter.exists_slow_diagonal_of_eventually hprop
  have hnormOut := (FiniteMeasure.tendsto_normalize_of_tendsto hout hγ).comp hktop
  have hmassOut := hout.mass.comp hktop
  have hprob : Tendsto (fun n => (α (k n) n).normalize) atTop (𝓝 γ.normalize) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hbound : ∀ᶠ n in atTop, dist (α (k n) n).normalize γ.normalize ≤
        η (k n) + dist (β (k n)).normalize γ.normalize := by
      filter_upwards [hkp] with n hn
      exact (dist_triangle _ _ _).trans (add_le_add hn.2.1 le_rfl)
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hbound
    simpa only [Function.comp_apply, add_zero] using
      (hηlim.comp hktop).add (tendsto_iff_dist_tendsto_zero.mp hnormOut)
  have hmass : Tendsto (fun n => (α (k n) n).mass) atTop (𝓝 γ.mass) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hbound : ∀ᶠ n in atTop, dist (α (k n) n).mass γ.mass ≤
        η (k n) + dist (β (k n)).mass γ.mass := by
      filter_upwards [hkp] with n hn
      exact (dist_triangle _ _ _).trans (add_le_add hn.2.2 le_rfl)
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hbound
    simpa only [Function.comp_apply, add_zero] using
      (hηlim.comp hktop).add (tendsto_iff_dist_tendsto_zero.mp hmassOut)
  exact ⟨k, hk, hktop, hkp.mono fun _ h => h.1,
    (FiniteMeasure.tendsto_normalize_iff_tendsto hγ).mp ⟨hprob, hmass⟩⟩

end RicciFlow.Analysis.Estimates
