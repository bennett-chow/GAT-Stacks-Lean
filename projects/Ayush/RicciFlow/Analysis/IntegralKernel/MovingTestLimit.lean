/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.ContinuousPairing
import Mathlib.Topology.UrysohnsLemma

/-!
# Moving bounded measurable tests for an actual delta family

A positive unit-mass continuous density family converging against continuous
fixed tests also converges against uniformly bounded measurable moving tests
with a joint limit at the pole. The actual base measures may vary.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MeasureTheory
variable {T X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

private theorem integrable_density_mul_bounded
    (μ : Measure X) [IsFiniteMeasure μ] {ρ w : X → ℝ}
    (hc : Continuous ρ) (hp : ∀ x, 0 ≤ ρ x) (hw : Measurable w)
    {C : ℝ} (hb : ∀ x, |w x| ≤ C) : Integrable (fun x => ρ x * w x) μ := by
  have hi : Integrable ρ μ :=
    integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  apply (hi.mul_const C).mono' (hc.measurable.mul hw).aestronglyMeasurable
  filter_upwards with x
  change ‖ρ x * w x‖ ≤ ρ x * C
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp x)]
  exact mul_le_mul_of_nonneg_left (hb x) (hp x)

/-- Actual positive unit-mass densities with the continuous-test delta law
admit bounded measurable moving tests jointly converging at the pole. -/
theorem tendsto_integral_moving_test
    (L : Filter T) (μ : T → Measure X) [∀ t, IsFiniteMeasure (μ t)]
    (ρ : T → X → ℝ) (p : X)
    (hρ : ∀ᶠ t in L, Continuous (ρ t) ∧ (∀ x, 0 ≤ ρ t x) ∧ (∫ x, ρ t x ∂μ t) = 1)
    (hδ : ∀ φ : X → ℝ, Continuous φ →
      Tendsto (fun t => ∫ x, ρ t x * φ x ∂μ t) L (𝓝 (φ p)))
    (w : T → X → ℝ) (w₀ : ℝ) (hw : ∀ᶠ t in L, Measurable (w t))
    (hb : ∃ C ≥ 0, ∀ᶠ t in L, ∀ x, |w t x| ≤ C)
    (hl : Tendsto (Function.uncurry w) (L ×ˢ 𝓝 p) (𝓝 w₀)) :
    (∀ᶠ t in L, Integrable (fun x => ρ t x * w t x) (μ t)) ∧
      Tendsto (fun t => ∫ x, ρ t x * w t x ∂μ t) L (𝓝 w₀) := by
  obtain ⟨C, hC, hb⟩ := hb
  have hiw : ∀ᶠ t in L, Integrable (fun x => ρ t x * w t x) (μ t) := by
    filter_upwards [hρ, hw, hb] with t ht hwt hbt
    exact integrable_density_mul_bounded (μ t) ht.1 ht.2.1 hwt hbt
  refine ⟨hiw, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hη : 0 < ε / 2 := half_pos hε
  have hnear := hl.eventually (Metric.ball_mem_nhds w₀ hη)
  obtain ⟨A, hA, U, hU, hAU⟩ := mem_prod_iff.mp hnear
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hU
  obtain ⟨φ, hφp, hφout, hφ⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := p)) hV.isClosed_compl
    (by simpa only [disjoint_singleton_left, mem_compl_iff, not_not] using hpV)
  have hφp' : φ p = 0 := hφp (mem_singleton p)
  let B := C + |w₀| + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  have hφlim : Tendsto (fun t => ∫ x, ρ t x * φ x ∂μ t) L (𝓝 (0 : ℝ)) := by
    simpa only [hφp'] using hδ φ φ.continuous
  have hsmall := hφlim.eventually (Metric.ball_mem_nhds (0 : ℝ) (div_pos hη hB))
  filter_upwards [hρ, hw, hb, hiw, hA, hsmall] with t ht hwt hbt hit htA hsmallt
  have hiρ : Integrable (ρ t) (μ t) :=
    integrableOn_univ.mp (ht.1.continuousOn.integrableOn_compact isCompact_univ)
  have hiφ : Integrable (fun x => ρ t x * φ x) (μ t) :=
    integrableOn_univ.mp ((ht.1.mul φ.continuous).continuousOn.integrableOn_compact isCompact_univ)
  have he : (∫ x, ρ t x * w t x ∂μ t) - w₀ = ∫ x, ρ t x * (w t x - w₀) ∂μ t := by
    simp_rw [mul_sub]
    rw [integral_sub hit (hiρ.mul_const w₀), integral_mul_const, ht.2.2, one_mul]
  have hbound (x : X) : ‖ρ t x * (w t x - w₀)‖ ≤
      ρ t x * (ε / 2) + B * (ρ t x * φ x) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ht.2.1 x)]
    by_cases hx : x ∈ V
    · have hs : |w t x - w₀| < ε / 2 := by
        have hh := hAU (a := (t, x)) ⟨htA, hVU hx⟩
        change dist (w t x) w₀ < ε / 2 at hh
        simpa only [Real.dist_eq] using hh
      exact (mul_le_mul_of_nonneg_left hs.le (ht.2.1 x)).trans
        (le_add_of_nonneg_right (mul_nonneg hB.le (mul_nonneg (ht.2.1 x) (hφ x).1)))
    · have hs : |w t x - w₀| ≤ B := by
        calc
          _ ≤ |w t x| + |w₀| := abs_sub _ _
          _ ≤ B := by dsimp only [B]; linarith [hbt x]
      have ho : φ x = 1 := hφout hx
      rw [ho, mul_one]
      nlinarith [ht.2.1 x, mul_le_mul_of_nonneg_left hs (ht.2.1 x)]
  have hn := norm_integral_le_of_norm_le
    ((hiρ.mul_const (ε / 2)).add (hiφ.const_mul B)) (Eventually.of_forall hbound)
  dsimp only [Pi.add_apply] at hn
  rw [integral_add (hiρ.mul_const (ε / 2)) (hiφ.const_mul B), integral_mul_const,
    integral_const_mul, ht.2.2, one_mul] at hn
  rw [Real.dist_eq, he]
  have hs : |∫ x, ρ t x * φ x ∂μ t| < (ε / 2) / B := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hsmallt
  have hs' : B * (∫ x, ρ t x * φ x ∂μ t) < ε / 2 := by
    have hh := (lt_div_iff₀ hB).mp ((le_abs_self _).trans_lt hs)
    linarith
  exact lt_of_le_of_lt hn (by linarith)

end MeasureTheory
