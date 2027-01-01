/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashWeakPole

/-! # Weak terminal attainment for the true conjugate row in a metric flow -/
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Topology Bamler
open scoped Topology ENNReal NNReal
namespace BryantBlueprint
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Bounded slice-measurable functions continuous at the pole converge in mean in
the actual earlier heat law. This directly allows different functions at each time. -/
theorem tendsto_integral_kernel_to_pole {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (x : F.SpaceTime) (hx : MetricFlow.IsLeftAccumulationTime I x.time)
    {ι : Type*} {l : Filter ι} (s : ι → I) (hs : ∀ i, s i ≤ x.time)
    (ht : Tendsto (fun i => (s i : ℝ)) l (𝓝 (x.time : ℝ)))
    (w : F.SpaceTime → ℝ) (hw : ContinuousAt w x) {C : ℝ} (hC : ∀ z, |w z| ≤ C)
    (hm : ∀ i, Measurable (fun y : F.Slice (s i) => w ⟨s i,y⟩)) :
    Tendsto (fun i => ∫ y, w ⟨s i,y⟩ ∂F.kernel (s i) x.time (hs i) x.point) l (𝓝 (w x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let A := (2*C+1)/(ε/2)
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC x)
  have hA : 0 < A := div_pos (by positivity) (half_pos hε)
  let V := Metric.ball (w x) (ε/2)
  let U : Set F.SpaceTime := w ⁻¹' V
  have hU : U ∈ 𝓝 x := hw (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [eventually_mass_in_spacetime_nhds hF x hx s hs ht hU hA] with i hi
  let ν := F.kernel (s i) x.time (hs i) x.point
  let f (y : F.Slice (s i)) := w ⟨s i,y⟩
  let B := f ⁻¹' V
  have hB : MeasurableSet B := (hm i) Metric.isOpen_ball.measurableSet
  have hbmass : ν Bᶜ ≤ (ENNReal.ofReal A)⁻¹ := by
    rw [prob_compl_eq_one_sub hB]
    exact tsub_le_iff_left.2 (tsub_le_iff_right.1 hi)
  have hbR : ν.real Bᶜ ≤ A⁻¹ := by
    rw [measureReal_def,← ENNReal.ofReal_inv_of_pos hA] at *
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbmass
  have hi₀ : Integrable f ν := Integrable.of_bound (hm i).aestronglyMeasurable C
    (Eventually.of_forall fun y => hC ⟨s i,y⟩)
  let g := Bᶜ.indicator (fun _ : F.Slice (s i) => (1 : ℝ))
  have hg : Integrable g ν := (integrable_const _).indicator hB.compl
  have hpoint (y : F.Slice (s i)) : |f y-w x| ≤ ε/2+2*C*g y := by
    by_cases hy : y ∈ B
    · rw [show g y = 0 from indicator_of_notMem (notMem_compl_iff.mpr hy) _,mul_zero,add_zero]
      exact (Metric.mem_ball.mp hy).le
    · rw [show g y = 1 from indicator_of_mem hy _,mul_one]
      have h := (abs_sub (f y) (w x)).trans (add_le_add (hC ⟨s i,y⟩) (hC x))
      linarith only [h,hε]
  have hcmp := integral_mono (hi₀.sub (integrable_const (w x))).abs
    ((integrable_const (ε/2)).add (hg.const_mul (2*C))) hpoint
  change (∫ y, |f y-w x| ∂ν) ≤ ∫ y, ε/2+2*C*g y ∂ν at hcmp
  rw [integral_add (integrable_const _) (hg.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul,show (∫ y, g y ∂ν) = ν.real Bᶜ from by
      simpa only [g,smul_eq_mul,mul_one] using integral_indicator_const (μ := ν) (1 : ℝ) hB.compl]
    at hcmp
  change dist (∫ y, f y ∂ν) (w x) < ε
  rw [Real.dist_eq,← show (∫ y, f y-w x ∂ν) = (∫ y, f y ∂ν)-w x by
    rw [integral_sub hi₀ (integrable_const _),integral_const,probReal_univ,one_smul]]
  apply abs_integral_le_integral_abs.trans_lt (hcmp.trans_lt ?_)
  have htail := mul_le_mul_of_nonneg_left hbR (show 0 ≤ 2*C by positivity)
  have hscale : 2*C*A⁻¹ < ε/2 := by
    rw [← div_eq_mul_inv,div_lt_iff₀ hA]
    dsimp only [A]
    rw [mul_div_cancel₀ _ (half_pos hε).ne']
    linarith
  linarith only [htail,hscale]

end BryantBlueprint
