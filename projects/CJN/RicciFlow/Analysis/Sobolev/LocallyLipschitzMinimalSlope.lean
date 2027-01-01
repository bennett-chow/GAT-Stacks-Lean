/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.LocallyLipschitzRelaxedSlope
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Canonical slopes are bounded by the local asymptotic slope

On proper spaces with a measure finite on compact sets, the raw slope of a
locally Lipschitz function is L2 on every bounded ball. Exact restriction
therefore bounds the canonical slope pointwise for any globally finite-energy
class, without requiring the raw slope to be globally L2.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem memLp_asymptoticLipschitz_restrict_ball {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {f : X → ℝ} (hf : LocallyLipschitz f)
    (o : X) (r : ℝ) :
    MemLp (fun x => (asymptoticLipschitz f x).toReal) 2 (μ.restrict (ball o r)) := by
  let : IsFiniteMeasure (μ.restrict (ball o r)) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top (isCompact_closedBall o r).measure_lt_top.ne
      (measure_mono ball_subset_closedBall))
  obtain ⟨K, hK⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall o (r+1))
  apply MemLp.of_bound (measurable_asymptoticLipschitz f).ennreal_toReal.aestronglyMeasurable
    (K : ℝ)
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  have hx' : x ∈ ball o (r+1) := (ball_subset_ball (by linarith)) hx
  obtain ⟨ε, hε, hεball⟩ := Metric.isOpen_iff.mp isOpen_ball x hx'
  have hb := asymptoticLipschitz_le_of_lipschitzOn hε
    (hK.mono (hεball.trans ball_subset_closedBall))
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ENNReal.coe_ne_top hb

variable [Nonempty X]
theorem minimalRelaxedSlope_le_asymptoticLipschitz {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {f : X → ℝ} (hf : LocallyLipschitz f)
    (hmem : MemLp f 2 μ) (hu : cheegerEnergy μ (hmem.toLp f) ≠ ∞) :
    ∀ᵐ x ∂μ, minimalRelaxedSlope (hmem.toLp f) hu x ≤
      (asymptoticLipschitz f x).toReal := by
  let o : X := Classical.choice inferInstance
  let u := hmem.toLp f
  have hlocal (n : ℕ) : ∀ᵐ x ∂μ, x ∈ ball o (n : ℝ) →
      minimalRelaxedSlope u hu x ≤ (asymptoticLipschitz f x).toReal := by
    let hm := memLp_asymptoticLipschitz_restrict_ball (μ := μ) hf o (n : ℝ)
    let G := hm.toLp (fun x => (asymptoticLipschitz f x).toReal)
    have hrel : IsRelaxedSlope (μ.restrict (ball o (n : ℝ)))
        (Lp.restrictL2 μ (ball o (n : ℝ)) u) G := by
      rw [show u = hmem.toLp f from rfl, Lp.restrictL2_toLp]
      apply isRelaxedSlope_of_locallyLipschitz hf (hmem.restrict _) G
      exact hm.coeFn_toLp.symm.le
    have hle := minimalRelaxedSlope_le _
      (cheegerEnergy_restrict_ne_top u hu (ball o (n : ℝ))) hrel
    rw [minimalRelaxedSlope_open_restrict u hu isOpen_ball] at hle
    apply (ae_restrict_iff' isOpen_ball.measurableSet).mp
    filter_upwards [(Lp.coeFn_le _ _).mpr hle,
      Lp.coeFn_restrictL2 μ (ball o (n : ℝ)) (minimalRelaxedSlope u hu), hm.coeFn_toLp]
      with x hx hy hz
    exact hy.symm.le.trans (hx.trans hz.le)
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, x ∈ ball o (n : ℝ) →
      minimalRelaxedSlope u hu x ≤ (asymptoticLipschitz f x).toReal :=
    ae_all_iff.mpr hlocal
  filter_upwards [hall] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x o)
  exact hx n hn
end MeasureTheory
