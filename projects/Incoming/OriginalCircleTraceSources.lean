/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLowerFatou
import OriginalQuadraticCutoffSources

/-! # Integrated trace from nonnegative circle defects -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The submean is required throughout the intermediate ball.
Only the inner ball needs an almost everywhere second-order limit.
No prior integrability of the directional trace L is used. -/
def nativeCircleTraceContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (y d : E) (s A : ℝ) (v L : E → ℝ), 0 < s → Measurable v → Measurable L →
    let B := Metric.ball y s
    let U := Metric.ball y (2 * s)
    let J := fun (h : ℝ) (x : E) =>
      Real.circleAverage (fun z : ℂ => v (x + z • d) - v x) 0 h
    (∃ M : ℝ, ∀ x ∈ U, 0 ≤ A - v x ∧ A - v x ≤ M) →
    (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball y (3 * s / 2), 0 ≤ J h x) →
    (∀ᵐ x ∂ρ.restrict B, Tendsto (fun h => J h x / h ^ 2) (𝓝[>] 0) (𝓝 (L x))) →
    IntegrableOn L B ρ ∧ (∀ᵐ x ∂ρ.restrict B, 0 ≤ L x) ∧
    s ^ 2 * (∫ x in B, L x ∂ρ) ≤ ‖d‖ ^ 2 * ∫ x in U, |v x - A| ∂ρ

open Metric

/-- Small shifts from the intermediate ball only see the original
deficit. Use the global zero extension solely for translation. -/
theorem native_circle_trace : nativeCircleTraceContract := by
  intro E _ _ _ _ _ ρ _ y d s A v L hs hv hL B U J hb hmean ht
  obtain ⟨M, hM⟩ := hb
  let R := 3 * s / 2
  let V := ball y R
  let μ := ρ.restrict B
  let ν := ρ.restrict V
  let D := U.indicator (fun x => A - v x)
  let K := fun x => max 0 (R ^ 2 - ‖x - y‖ ^ 2)
  let P := fun h x => Real.circleAverage (fun z : ℂ => D x - D (x + z • d)) 0 h
  let G := fun h x => K x * P h x / h ^ 2
  have hR : 0 < R := by unfold R; positivity
  have hBU : B ⊆ V := ball_subset_ball (by unfold R; linarith)
  have hVU : V ⊆ U := ball_subset_ball (by unfold R; linarith)
  have hsub : μ ≤ ν := Measure.restrict_mono hBU le_rfl
  have hU : MeasurableSet U := measurableSet_ball
  have hfin : IsFiniteMeasure (ρ.restrict U) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hm : Measurable D := (measurable_const.sub hv).indicator hU
  have hn (x) : 0 ≤ D x := by
    by_cases hx : x ∈ U
    · rw [show D x = A - v x from indicator_of_mem hx _]
      exact (hM x hx).1
    · exact (indicator_of_notMem hx _).ge
  have hbd : ∃ b : ℝ, ∀ x, D x ≤ b := by
    refine ⟨max 0 M, fun x => ?_⟩
    by_cases hx : x ∈ U
    · exact (indicator_of_mem hx _).trans_le ((hM x hx).2.trans (le_max_right _ _))
    · exact (indicator_of_notMem hx _).trans_le (le_max_left _ _)
  have hi : Integrable D ρ := by
    apply (integrable_indicator_iff hU).mpr
    refine Integrable.of_bound (measurable_const.sub hv).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hM x hx).1]
    exact (hM x hx).2
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ V, P h x = J h x := by
    have hl : Tendsto (fun h : ℝ => |h| * ‖d‖) (𝓝[>] 0) (𝓝 0) := by
      have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hh.abs.mul_const ‖d‖
    filter_upwards [hl.eventually (gt_mem_nhds (half_pos hs))] with h hh
    intro x hx
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hz' : ‖z‖ = |h| := by simpa only [mem_sphere, dist_zero_right] using hz
    have he : x + z • d ∈ U := by
      have hstep : dist (x + z • d) x < s / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hz']
        exact hh
      have hx' : dist x y < 3 * s / 2 := mem_ball.mp hx
      exact mem_ball.mpr (by linarith only [dist_triangle (x + z • d) x y, hstep, hx'])
    change D x - D (x + z • d) = v (x + z • d) - v x
    unfold D
    rw [indicator_of_mem (hVU hx), indicator_of_mem he]
    ring
  have hvalid : ∀ᶠ h in 𝓝[>] (0 : ℝ), Integrable (G h) μ ∧
      (∀ᵐ x ∂μ, 0 ≤ G h x) ∧ (∫ x, G h x ∂μ) ≤ ‖d‖ ^ 2 * ∫ x, D x ∂ρ := by
    filter_upwards [hsmall, hmean, self_mem_nhdsWithin] with h hh hJ hh0
    have hpos : 0 < h := hh0
    obtain ⟨hj, hval⟩ := native_circle_deficit ρ y d R h D hR hm hi hn hbd
    have hg : Integrable (G h) ν := Integrable.div_const hj _
    have hk : ∀ᵐ x ∂ν, 0 ≤ G h x := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      unfold G
      rw [hh x hx]
      exact div_nonneg (mul_nonneg (le_max_left _ _) (hJ x hx)) (sq_nonneg _)
    refine ⟨hg.mono_measure hsub, hk.filter_mono (ae_mono hsub),
      (integral_mono_measure hsub hk hg).trans ?_⟩
    unfold G
    rw [integral_div]
    apply (div_le_iff₀ (by positivity : 0 < h ^ 2)).mpr
    exact hval.trans_eq (by ring)
  have hlim : ∀ᵐ x ∂μ, 0 ≤ L x ∧
      ∃ a : ℝ, s ^ 2 * L x ≤ a ∧ Tendsto (fun h => G h x) (𝓝[>] 0) (𝓝 a) := by
    filter_upwards [ht, ae_restrict_mem measurableSet_ball] with x hx hxB
    have hn' : 0 ≤ L x :=
      ge_of_tendsto hx (hmean.mono fun h hj => div_nonneg (hj x (hBU hxB)) (sq_nonneg _))
    have hk : s ^ 2 ≤ K x := by
      have hx' : ‖x - y‖ < s := by simpa [B, mem_ball, dist_eq_norm] using hxB
      refine le_trans ?_ (le_max_right _ _)
      unfold R
      nlinarith only [sq_nonneg s, pow_le_pow_left₀ (norm_nonneg _) hx'.le 2]
    refine ⟨hn', K x * L x, mul_le_mul_of_nonneg_right hk hn', ?_⟩
    apply (hx.const_mul (K x)).congr'
    filter_upwards [hsmall] with h hh
    unfold G
    rw [hh x (hBU hxB), mul_div_assoc]
  have hnL := hlim.mono fun _ hx => hx.1
  obtain ⟨hI, hle⟩ := native_lower_fatou μ (𝓝[>] 0) G (fun x => s ^ 2 * L x) _
    (measurable_const.mul hL) (hnL.mono fun _ hx => mul_nonneg (sq_nonneg _) hx)
    hvalid (hlim.mono fun _ hx => hx.2)
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hs.ne')) L).mp hI,
    hnL, ?_⟩
  rw [integral_const_mul] at hle
  refine hle.trans_eq (congrArg (fun t => ‖d‖ ^ 2 * t) ?_)
  unfold D
  rw [integral_indicator hU]
  refine integral_congr_ae ((ae_restrict_mem hU).mono fun x hx => ?_)
  change A - v x = |v x - A|
  rw [abs_sub_comm, abs_of_nonneg (hM x hx).1]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_circle_trace))

end DifferentialGeometry.PDE.RicciFlow
end
