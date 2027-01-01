/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HilbertTriple.TimeMollification
import DifferentialGeometry.Analysis.Integration.Lp.Bilinear

/-! Native dual pairing, regular energy identity, and quantitative limit obligations. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Pro.HilbertTriple
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
variable (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace V] in
/-- L2(V*) times L2(V) is integrable in the actual time measure. -/
theorem dual_pair_integrable (T : ℝ) (g : timeL2 (V →L[ℝ] ℝ) T) (u : timeL2 V T) :
    Integrable (fun t => g t (u t)) (timeMeasure T) := by
  exact MeasureTheory.integrable_bilinear_of_apply_aestronglyMeasurable
    (fun _ : ℝ => ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ))
    (fun _ _ => aestronglyMeasurable_const)
    (Eventually.of_forall fun _ => le_rfl) (Lp.memLp g) (Lp.memLp u)

/-- A regular V curve already has the precise mass-dual energy identity. -/
theorem regular_energy (ι : V →L[ℝ] W) (T : ℝ) (v : timeH1 V T)
    (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    ‖ι (v.toFun b)‖ ^ 2 - ‖ι (v.toFun a)‖ ^ 2 =
      ∫ t in a..b, 2 * massOnV V W ι (v.deriv t) (v.toFun t) := by
  obtain ⟨q, _, hq, hqd⟩ := exists_timeH1_comp_clm ι v
  have he := q.norm_sq_sub_norm_sq_eq_two_intervalIntegral ha hb
  rw [hq b hb, hq a ha] at he
  refine he.trans ?_
  apply intervalIntegral.integral_congr_ae
  have hd := hqd.filter_mono (ae_mono (Measure.restrict_mono
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) le_rfl))
  apply ae_imp_of_ae_restrict
  filter_upwards [hd, ae_restrict_mem measurableSet_uIoc] with t ht htab
  rw [ht, hq t (uIcc_subset_Icc ha hb (uIoc_subset_uIcc htab))]
  simp only [massOnV_apply, real_inner_comm]

/-- Uniform estimate obtained by integrating the regular energy identity in its base time.
The mass derivative, rather than the strong V derivative, controls the second term. -/
def UniformEstimateContract : Prop :=
  ∀ (ι : V →L[ℝ] W) T, 0 < T → ∀ (v : timeH1 V T) t,
    t ∈ Icc (0 : ℝ) T →
    ‖ι (v.toFun t)‖ ^ 2 ≤
      (‖ι‖ ^ 2 / T) * ‖v.toFunL2‖ ^ 2 +
      2 * ‖(massOnV V W ι).compLpL 2 (timeMeasure T) v.deriv‖ * ‖v.toFunL2‖

/-- Strong L2 convergence of both factors produces L1 convergence of their evaluation.
No desired energy identity or endpoint is an input. -/
def ProductLimitContract : Prop :=
  ∀ T : ℝ, ∀ (g : ℕ → timeL2 (V →L[ℝ] ℝ) T) (u : ℕ → timeL2 V T)
    (g₀ : timeL2 (V →L[ℝ] ℝ) T) (u₀ : timeL2 V T),
    Tendsto g atTop (𝓝 g₀) → Tendsto u atTop (𝓝 u₀) →
    Tendsto (fun n => ∫ t, ‖g n t (u n t) - g₀ t (u₀ t)‖ ∂timeMeasure T)
      atTop (𝓝 (0 : ℝ))

omit [CompleteSpace V] in
/-- The exact algebraic splitting behind the L1 product limit. -/
theorem dual_pair_sub (a b : V →L[ℝ] ℝ) (x y : V) :
    a x - b y = (a - b) x + b (x - y) := by
  simp only [sub_apply, map_sub]
  ring

/-- L1 control implies convergence of every oriented interval integral. -/
def IntervalLimitContract : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
    (∀ n, Integrable (f n) (timeMeasure T)) → Integrable g (timeMeasure T) →
    Tendsto (fun n => ∫ t, ‖f n t - g t‖ ∂timeMeasure T) atTop (𝓝 0) →
    ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
      Tendsto (fun n => ∫ t in a..b, f n t) atTop (𝓝 (∫ t in a..b, g t))
end Pro.HilbertTriple
