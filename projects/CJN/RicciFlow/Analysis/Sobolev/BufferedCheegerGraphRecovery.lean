/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.BufferedCheegerRecovery
import RicciFlow.Analysis.Estimates.ScalarGraphRecovery
import RicciFlow.Analysis.Sobolev.AsymptoticSlopeL2

/-! Finite Cheeger-energy recovery in one support buffer, retaining actual
scalar graph laws and real integral energies. The measurable representative
agrees almost everywhere with the given L2 class. Squared scalar norms and
squared asymptotic-slope integrals converge, with the factor two explicit. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Sobolev

private theorem norm_toLp_sq_integral
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Fixed-buffer recovery of every finite Cheeger-energy class, retaining an
actual measurable representative, weak graph laws, squared norms, and convergence
of the actual squared asymptotic-slope integrals with the factor two explicit. -/
theorem exists_buffered_cheeger_graph_recovery
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (o : Y) {a b : ℝ} (hab : a < b) (ν : FiniteMeasure Y)
    (hν : ∀ᵐ y ∂(ν : Measure Y), y ∈ Metric.ball o a)
    (u : Lp ℝ 2 (ν : Measure Y)) (hu : cheegerEnergy (ν : Measure Y) u ≠ (⊤ : ℝ≥0∞)) :
    ∃ (v : Y → ℝ) (_ : Measurable v) (_ : (u : Y → ℝ) =ᵐ[(ν : Measure Y)] v)
      (f : ℕ → Y →ᵇ ℝ) (K : ℕ → ℝ≥0),
      (∀ j, LipschitzWith (K j) (f j)) ∧ (∀ j, HasCompactSupport (f j : Y → ℝ)) ∧
      (∀ j, tsupport (f j : Y → ℝ) ⊆ Metric.closedBall o b) ∧
      (∀ j, MemLp (f j) 2 (ν : Measure Y)) ∧
      Tendsto (fun j => ν.map (fun y => (y, f j y))) atTop
        (𝓝 (ν.map (fun y => (y, v y)))) ∧
      Tendsto (fun j => ∫ y, f j y ^ 2 ∂(ν : Measure Y)) atTop (𝓝 (‖u‖ ^ 2)) ∧
      Tendsto (fun j => ∫ y, (asymptoticLipschitz (f j) y).toReal ^ 2 ∂(ν : Measure Y))
        atTop (𝓝 (2 * (cheegerEnergy (ν : Measure Y) u).toReal)) := by
  let : Nonempty Y := ⟨o⟩
  obtain ⟨f, K, hK, hc, hs, hf, hlim, hE⟩ :=
    exists_cheegerEnergy_recovery_supported_in_ball o hab hν u hu
  let v : Y → ℝ := (Lp.memLp u).aestronglyMeasurable.mk u
  have hvm : Measurable v := (Lp.memLp u).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have huv : (u : Y → ℝ) =ᵐ[(ν : Measure Y)] v := (Lp.memLp u).aestronglyMeasurable.ae_eq_mk
  have hv : MemLp v 2 (ν : Measure Y) := (Lp.memLp u).ae_eq huv
  have hvLp : hv.toLp v = u := by
    calc
      _ = (Lp.memLp u).toLp u := MemLp.toLp_congr hv (Lp.memLp u) huv.symm
      _ = u := Lp.toLp_coeFn u (Lp.memLp u)
  have hL2 : Tendsto (fun j => eLpNorm (fun y => f j y - v y) 2 (ν : Measure Y))
      atTop (𝓝 0) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => (f j : Y → ℝ)) hf v hv).mp
    rwa [hvLp]
  have hgraph := Estimates.tendsto_graph_of_eLpNorm_two ν (fun j => (f j : Y → ℝ)) v
    (fun j => (f j).continuous.measurable) hvm hf hv hL2
  have hnorm : Tendsto (fun j => ∫ y, f j y ^ 2 ∂(ν : Measure Y)) atTop (𝓝 (‖u‖ ^ 2)) := by
    simpa only [norm_toLp_sq_integral] using hlim.norm.pow 2
  have hsm (j : ℕ) : MemLp (fun y => (asymptoticLipschitz (f j) y).toReal) 2
      (ν : Measure Y) := by
    apply MemLp.of_bound (measurable_asymptoticLipschitz (f j)).ennreal_toReal.aestronglyMeasurable
      (K j : ℝ)
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono
      (by simp : (K j : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) (asymptoticLipschitz_le (hK j) y)
  have hraw (j : ℕ) : (∫ y, (asymptoticLipschitz (f j) y).toReal ^ 2 ∂(ν : Measure Y)) =
      2 * (lipschitzPreEnergy (ν : Measure Y) (f j)).toReal := by
    rw [lipschitzPreEnergy_eq_half_norm_slope_toLp_sq (hK j) (hsm j),
      norm_toLp_sq_integral, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    ring
  refine ⟨v, hvm, huv, f, K, hK, hc, hs, hf, hgraph, hnorm, ?_⟩
  simp_rw [hraw]
  exact ((ENNReal.tendsto_toReal hu).comp hE).const_mul 2

end RicciFlow.Analysis.Sobolev
