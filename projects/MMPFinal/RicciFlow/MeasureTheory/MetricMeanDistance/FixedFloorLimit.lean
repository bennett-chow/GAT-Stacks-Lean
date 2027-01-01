/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricMeanDistance.FixedFloor
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Actual fixed-floor endpoint limits

The actual profile mass and fixed denominator converge to positive limits.
An eventual normalized-profile cost bound and background bound then pass
through the exact floor decomposition, without normalizing later slices
or assuming convergence of their costs.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace MeasureTheory
/-- Actual fixed-floor costs inherit one-sided profile costs and the limiting normalizer. -/
theorem eventually_metricMeanDistance_withDensity_floor_le
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, PseudoMetricSpace (Ω i)] [∀ i, MeasurableSpace (Ω i)]
    (μ α : ∀ i, Measure (Ω i)) (F : ∀ i, Ω i → ℝ)
    (hF : ∀ i, ∀ᵐ x ∂μ i, 0 ≤ F i x)
    {c : ι → ℝ} {d ε C B : ℝ}
    (hd : 0 < d) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hc : Tendsto c l (nhds d))
    (hZ : Tendsto (fun i => ∫ x, F i x ∂μ i) l (nhds 1))
    (hcost : ∀ η > 0, ∀ᶠ i in l,
      metricMeanDistance ((μ i).withDensity
        (fun x => ENNReal.ofReal (F i x / (∫ y, F i y ∂μ i)))) (α i) ≤
          ENNReal.ofReal (C + η))
    (hback : ∀ᶠ i in l, metricMeanDistance (μ i) (α i) ≤ ENNReal.ofReal B) :
    ∀ δ > 0, ∀ᶠ i in l,
      metricMeanDistance ((μ i).withDensity
        (fun x => ENNReal.ofReal ((F i x + ε) / c i))) (α i) ≤
          ENNReal.ofReal ((C + ε * B) / d + δ) := by
  intro δ hδ
  let η := δ * d / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have ht : Tendsto
      (fun i => ((∫ x, F i x ∂μ i) * (C + η) + ε * B) / c i) l
      (nhds ((C + η + ε * B) / d)) := by
    simpa only [one_mul, Pi.div_def] using
      ((hZ.mul_const (C + η)).add_const (ε * B)).div hc hd.ne'
  have hgap : (C + η + ε * B) / d < (C + ε * B) / d + δ := by
    dsimp [η]
    field_simp
    nlinarith
  filter_upwards [hc.eventually_const_lt hd, hZ.eventually_const_lt zero_lt_one,
    hcost η hη, hback, ht.eventually_lt_const hgap] with i hci hZi hcost_i hback_i hti
  rw [metricMeanDistance_withDensity_add_div (hF i) hε hci hZi]
  have hmul := add_le_add
    (mul_le_mul' (le_refl (ENNReal.ofReal ((∫ x, F i x ∂μ i) / c i))) hcost_i)
    (mul_le_mul' (le_refl (ENNReal.ofReal (ε / c i))) hback_i)
  apply hmul.trans
  rw [← ENNReal.ofReal_mul (div_nonneg hZi.le hci.le),
    ← ENNReal.ofReal_mul (div_nonneg hε hci.le),
    ← ENNReal.ofReal_add
      (mul_nonneg (div_nonneg hZi.le hci.le) (add_nonneg hC hη.le))
      (mul_nonneg (div_nonneg hε hci.le) hB)]
  apply ENNReal.ofReal_le_ofReal
  convert hti.le using 1
  ring
end MeasureTheory
