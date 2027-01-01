/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.PointwiseMinimalRelaxedSlope

/-! Identifying actual upper slopes from a unit minimal relaxed slope. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

/-- If a unit-Lipschitz representative has constant one as its minimal relaxed
slope, its actual upper pointwise slope equals one almost everywhere. -/
theorem LipschitzWith.ae_pointwiseLipschitz_eq_one_of_minimal
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {F : X → ℝ} (hF : LipschitzWith 1 F)
    (f : Lp ℝ 2 μ) (hf : f =ᵐ[μ] F)
    (hmin : IsMinimalRelaxedSlope μ f
      ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ)))) :
    ∀ᵐ x ∂μ, pointwiseLipschitz F x = 1 := by
  have hσ := hF.memLp_pointwiseLipschitz_toReal (μ := μ)
  let v : Lp ℝ 2 μ := hσ.toLp _
  have hrel : IsRelaxedSlope μ f v := by
    apply subset_closure
    refine ⟨F, 1, hF, hf.symm, ?_⟩
    exact hσ.coeFn_toLp.mono fun _ hx => hx.symm.le
  filter_upwards [hmin.ae_le hrel, (memLp_const (1 : ℝ)).coeFn_toLp (μ := μ) (p := 2),
    hσ.coeFn_toLp] with x h1 h2 h3
  change v x = (pointwiseLipschitz F x).toReal at h3
  have hlo : 1 ≤ (pointwiseLipschitz F x).toReal := by simpa only [h2, h3] using h1
  have heq : (pointwiseLipschitz F x).toReal = 1 :=
    le_antisymm (by simpa only [NNReal.coe_one] using hF.pointwiseLipschitz_toReal_le x) hlo
  have hn : pointwiseLipschitz F x ≠ ∞ :=
    ne_of_lt ((hF.pointwiseLipschitz_le x).trans_lt ENNReal.coe_lt_top)
  rw [← ENNReal.ofReal_toReal hn, heq, ENNReal.ofReal_one]
