/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HilbertTriple.ProofReflection

/-! Quantitative L1 convergence of the actual dual pairing and every oriented interval.
The private norm-product calculation uses the existing native real L2 inner product. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Pro.HilbertTriple
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private theorem integral_norm_product_bound {A X Y : Type*} [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {μ : Measure A}
    (u : Lp X 2 μ) (v : Lp Y 2 μ) :
    (∫ t, ‖u t‖ * ‖v t‖ ∂μ) ≤ ‖u‖ * ‖v‖ := by
  let un : Lp ℝ 2 μ := (Lp.memLp u).norm.toLp (fun t => ‖u t‖)
  let vn : Lp ℝ 2 μ := (Lp.memLp v).norm.toLp (fun t => ‖v t‖)
  have he : (∫ t, ‖u t‖ * ‖v t‖ ∂μ) = inner ℝ un vn := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(Lp.memLp u).norm.coeFn_toLp, (Lp.memLp v).norm.coeFn_toLp]
      with t hu hv
    rw [Real.inner_apply, show un t = ‖u t‖ from hu, show vn t = ‖v t‖ from hv]
  have hu : ‖un‖ = ‖u‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp u).aestronglyMeasurable, Lp.norm_def]
  have hv : ‖vn‖ = ‖v‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp v).aestronglyMeasurable, Lp.norm_def]
  rw [he, ← hu, ← hv]
  exact real_inner_le_norm _ _

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The actual dual evaluation is controlled in L1 by its two native L2 norms. -/
theorem dual_pair_L1_bound (T : ℝ) (g : timeL2 (V →L[ℝ] ℝ) T)
    (u : timeL2 V T) :
    (∫ t, ‖g t (u t)‖ ∂timeMeasure T) ≤ ‖g‖ * ‖u‖ := by
  calc
    _ ≤ ∫ t, ‖g t‖ * ‖u t‖ ∂timeMeasure T := by
      apply integral_mono_ae (dual_pair_integrable V T g u).norm
        ((Lp.memLp g).norm.integrable_mul (Lp.memLp u).norm)
      exact Eventually.of_forall fun t => (g t).le_opNorm (u t)
    _ ≤ _ := integral_norm_product_bound g u

/-- A two-factor difference bound keeps both strong-L2 errors, with no asserted limit. -/
theorem dual_pair_L1_difference_bound (T : ℝ)
    (g g₀ : timeL2 (V →L[ℝ] ℝ) T) (u u₀ : timeL2 V T) :
    (∫ t, ‖g t (u t) - g₀ t (u₀ t)‖ ∂timeMeasure T) ≤
      ‖g - g₀‖ * ‖u‖ + ‖g₀‖ * ‖u - u₀‖ := by
  have hi := ((dual_pair_integrable V T g u).sub
    (dual_pair_integrable V T g₀ u₀)).norm
  have hi₁ := (dual_pair_integrable V T (g - g₀) u).norm
  have hi₂ := (dual_pair_integrable V T g₀ (u - u₀)).norm
  calc
    _ ≤ ∫ t, (‖(g - g₀) t (u t)‖ + ‖g₀ t ((u - u₀) t)‖) ∂timeMeasure T := by
      apply integral_mono_ae hi (hi₁.add hi₂)
      filter_upwards [Lp.coeFn_sub g g₀, Lp.coeFn_sub u u₀] with t hg hu
      change ‖g t (u t) - g₀ t (u₀ t)‖ ≤
        ‖(g - g₀) t (u t)‖ + ‖g₀ t ((u - u₀) t)‖
      rw [hg, hu, dual_pair_sub V]
      exact norm_add_le _ _
    _ = (∫ t, ‖(g - g₀) t (u t)‖ ∂timeMeasure T) +
        ∫ t, ‖g₀ t ((u - u₀) t)‖ ∂timeMeasure T := integral_add hi₁ hi₂
    _ ≤ _ := add_le_add (dual_pair_L1_bound V T (g - g₀) u)
      (dual_pair_L1_bound V T g₀ (u - u₀))

/-- Strong convergence of both actual graph factors gives the required L1 product limit. -/
theorem product_limit_producer : ProductLimitContract V := by
  intro T g u g₀ u₀ hg hu
  have hbound : Tendsto
      (fun n => ‖g n - g₀‖ * ‖u n‖ + ‖g₀‖ * ‖u n - u₀‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] using
      (((hg.sub (tendsto_const_nhds (x := g₀))).norm.mul hu.norm).add
        ((tendsto_const_nhds (x := ‖g₀‖)).mul (hu.sub (tendsto_const_nhds (x := u₀))).norm))
  exact squeeze_zero (fun n => integral_nonneg fun t => norm_nonneg _)
    (fun n => dual_pair_L1_difference_bound V T (g n) g₀ (u n) u₀) hbound

/-- Every oriented subinterval integral is dominated by the full restricted L1 norm. -/
theorem norm_intervalIntegral_le_timeL1 {T a b : ℝ} {f : ℝ → ℝ}
    (hf : Integrable f (timeMeasure T)) (ha : a ∈ Icc (0 : ℝ) T)
    (hb : b ∈ Icc (0 : ℝ) T) :
    ‖∫ t in a..b, f t‖ ≤ ∫ t, ‖f t‖ ∂timeMeasure T := by
  calc
    _ ≤ ∫ t in uIoc a b, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ _ := setIntegral_mono_set hf.norm
      (Eventually.of_forall fun t => norm_nonneg _) (Eventually.of_forall
        (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)))

/-- Actual L1 convergence passes to all oriented interval integrals, including a>b. -/
theorem interval_limit_producer : IntervalLimitContract := by
  intro T _ f g hf hg hlim a b ha hb
  have hfI (n : ℕ) : IntervalIntegrable (f n) volume a b :=
    (IntegrableOn.mono_set (hf n) (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hgI : IntervalIntegrable g volume a b :=
    (IntegrableOn.mono_set hg (uIcc_subset_Icc ha hb)).intervalIntegrable
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  rw [← intervalIntegral.integral_sub (hfI n) hgI]
  exact norm_intervalIntegral_le_timeL1 ((hf n).sub hg) ha hb

end Pro.HilbertTriple
