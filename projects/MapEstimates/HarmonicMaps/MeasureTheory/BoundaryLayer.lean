/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Integral.Convergence
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import DifferentialGeometry.Analysis.Integration.Measure.EuclideanCoordinates
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# Boundary-layer limits from actual L² traces

Actual L² slice convergence determines weighted boundary flux. The product
normalization uses Fubini and the exact scalar Jacobian; a measure-preserving
linear chart transports the same function and test to Euclidean cylinders.
The finite spatial measure assumptions are retained on the trace limits. The
product normalization only requires an s-finite spatial measure.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace MeasureTheory

private theorem integral_mul_eq_l2_inner
    {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g : E → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]
  change f x * g x = g x * f x
  exact mul_comm _ _

/-- Actual L² convergence of both factors gives convergence of their integral
pairing, along an arbitrary filter. -/
theorem tendsto_integral_mul_of_l2_trace
    {E ι : Type*} [MeasurableSpace E] {μ : Measure E} {l : Filter ι}
    {f g : ι → E → ℝ} {f₀ g₀ : E → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hf₀ : MemLp f₀ 2 μ) (hg₀ : MemLp g₀ 2 μ)
    (hflim : Tendsto (fun i => eLpNorm (f i - f₀) 2 μ) l (𝓝 0))
    (hglim : Tendsto (fun i => eLpNorm (g i - g₀) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, f i x * g i x ∂μ) l
      (𝓝 (∫ x, f₀ x * g₀ x ∂μ)) := by
  have hfLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f₀ hf₀).2 hflim
  have hgLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg g₀ hg₀).2 hglim
  simpa only [← integral_mul_eq_l2_inner] using hfLp.inner (𝕜 := ℝ) hgLp

private theorem tendstoUniformlyOn_mul_towards_zero
    {F : ℝ → ℝ} {c : ℝ} (hF : Tendsto F (𝓝[>] 0) (𝓝 c)) :
    TendstoUniformlyOn (fun ε s => F (ε * s)) (fun _ => c)
      (𝓝[>] 0) (Icc 1 2) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (F t) c < δ :=
    hF.eventually (Metric.ball_mem_nhds c hδ)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨η, hη, hηsub⟩ := hev
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 2))]
      with ε hε hεη
  change 0 < ε at hε
  change ε < η / 2 at hεη
  intro s hs
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
  have hεs0 : 0 < ε * s := mul_pos hε hs0
  have hεsη : dist (ε * s) 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hεs0]
    have hmul : ε * s ≤ ε * 2 := mul_le_mul_of_nonneg_left hs.2 hε.le
    linarith
  have hh := hηsub ⟨Metric.mem_ball.mpr hεsη, hεs0⟩
  simpa only [mem_ofPred_eq, dist_comm] using hh

/-- A one-sided limit gives the limit of every fixed compact weighted boundary
layer. The factor `∫ k` is retained; no normalization is assumed. -/
theorem tendsto_weighted_boundaryLayer_of_tendsto
    {F k : ℝ → ℝ} {c : ℝ} (hFint : Integrable F)
    (hF : Tendsto F (𝓝[>] 0) (𝓝 c))
    (hk : Continuous k) (hkc : HasCompactSupport k)
    (hks : Function.support k ⊆ Icc 1 2) :
    Tendsto (fun ε => ∫ s, k s * F (ε * s)) (𝓝[>] 0)
      (𝓝 ((∫ s, k s) * c)) := by
  have huni := (tendstoUniformlyOn_mul_towards_zero hF).mono hks
  have hki : Integrable k := hk.integrable_of_hasCompactSupport hkc
  obtain ⟨B, hB⟩ := hkc.exists_bound_of_continuous hk
  have hFi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun s => k s * F (ε * s)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hFint.comp_mul_left' (ne_of_gt hε)).bdd_mul hk.aestronglyMeasurable
      (Eventually.of_forall hB)
  have hh := huni.integral_smul hki hFi (hki.smul_const c)
  simpa only [smul_eq_mul, integral_mul_const] using hh

/-- The normalized physical layer is exactly the fixed-interval expression used
above. This is the actual scalar change of variables, including its Jacobian. -/
private theorem normalized_boundaryLayer_eq {F k : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) :
    ε⁻¹ * (∫ t, k (t / ε) * F t) = ∫ s, k s * F (ε * s) := by
  have hh := Measure.integral_comp_mul_left
    (fun t => k (t / ε) * F t) ε
  simpa only [mul_div_cancel_left₀ _ hε.ne', abs_of_pos (inv_pos.mpr hε),
    smul_eq_mul] using hh.symm

section FiniteSpatialMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]

omit [NormedSpace ℝ E] in
private theorem lipschitz_test_slices_l2
    {φ : ℝ × E → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (hφ₀ : MemLp (fun x => φ (0, x)) 2 μ) :
    (∀ t : ℝ, MemLp (fun x => φ (t, x)) 2 μ) ∧
      Tendsto (fun t : ℝ => eLpNorm (fun x => φ (t, x) - φ (0, x)) 2 μ)
        (𝓝 0) (𝓝 0) := by
  have hbound (t : ℝ) (x : E) : ‖φ (t, x) - φ (0, x)‖ ≤ (L : ℝ) * |t| := by
    simpa only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, Real.norm_eq_abs,
      max_eq_left (abs_nonneg t)]
      using hφ.dist_le_mul (t, x) (0, x)
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => φ (t, x) - φ (0, x)) μ :=
    ((hφ.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (hφ.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have hdiff (t : ℝ) : MemLp (fun x => φ (t, x) - φ (0, x)) 2 μ :=
    MemLp.of_bound (hm t) ((L : ℝ) * |t|) (Eventually.of_forall (hbound t))
  refine ⟨fun t => ?_, ?_⟩
  · have heq : ((fun x => φ (t, x) - φ (0, x)) +
        (fun x => φ (0, x))) = (fun x => φ (t, x)) := by
      funext x
      exact sub_add_cancel _ _
    rw [← heq]
    exact (hdiff t).add hφ₀
  let M : ℝ≥0∞ := μ univ ^ (2 : ℝ≥0∞).toReal⁻¹
  have hM : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (measure_ne_top μ univ)
  have hs : Tendsto (fun t : ℝ => (L : ℝ) * |t|) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using
      (tendsto_const_nhds (x := (L : ℝ))).mul (continuous_abs.tendsto (0 : ℝ))
  have hlim : Tendsto (fun t : ℝ => M * ENNReal.ofReal ((L : ℝ) * |t|))
      (𝓝 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hs)
      (Or.inr hM)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le)
  intro t
  exact eLpNorm_le_of_ae_bound (hm t) (Eventually.of_forall (hbound t))

/-- A compact C¹ test has actual L² slices converging to its central slice on
every finite spatial measure. This is derived from its global Lipschitz bound. -/
private theorem l2_slices_tendsto_of_contDiff_compactSupport
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    (∀ t : ℝ, MemLp (fun x => φ (t, x)) 2 μ) ∧
      Tendsto (fun t : ℝ => eLpNorm (fun x => φ (t, x) - φ (0, x)) 2 μ)
        (𝓝 0) (𝓝 0) := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ one_ne_zero
  obtain ⟨B, hB⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hφ₀ : MemLp (fun x => φ (0, x)) 2 μ := by
    apply MemLp.of_bound
      (hφ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable B
    exact Eventually.of_forall fun x => hB (0, x)
  exact lipschitz_test_slices_l2 hL hφ₀

/-- The flux through a shrinking layer of an actual finite cylinder converges
to the actual L² trace paired with the central test. All source integrability
comes from the cylinder's L² function; no boundary weak identity is assumed. -/
theorem tendsto_finiteCylinder_boundaryLayer
    {u : ℝ × E → ℝ} {τ : E → ℝ} {b : ℝ} (hb : 0 < b)
    (hu : MemLp u 2 ((volume.restrict (Ioo 0 b)).prod μ))
    (hus : ∀ t ∈ Ioo 0 b, MemLp (fun x => u (t, x)) 2 μ)
    (hτ : MemLp τ 2 μ)
    (htrace : Tendsto (fun t => eLpNorm (fun x => u (t, x) - τ x) 2 μ)
      (𝓝[>] 0) (𝓝 0))
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {k : ℝ → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hks : Function.support k ⊆ Icc 1 2) :
    Tendsto (fun ε => ∫ s, k s * ∫ x, u (ε * s, x) * φ (ε * s, x) ∂μ)
      (𝓝[>] 0) (𝓝 ((∫ s, k s) * ∫ x, τ x * φ (0, x) ∂μ)) := by
  classical
  let v : ℝ → E → ℝ := fun t x => if t ∈ Ioo 0 b then u (t, x) else 0
  have hv (t : ℝ) : MemLp (v t) 2 μ := by
    by_cases ht : t ∈ Ioo 0 b
    · simpa only [v, ite_eq_left ht] using hus t ht
    · simp only [v, ite_eq_right ht]
      exact MemLp.zero'
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 b := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hb)]
      with t ht ht'
    exact ⟨ht, ht'⟩
  have hvlim : Tendsto (fun t => eLpNorm (v t - τ) 2 μ) (𝓝[>] 0) (𝓝 0) := by
    apply htrace.congr'
    filter_upwards [hsmall] with t ht
    simp only [v, ite_eq_left ht]
    rfl
  obtain ⟨hφs, hφlim⟩ :=
    l2_slices_tendsto_of_contDiff_compactSupport (μ := μ) hφ hφc
  have hpair := tendsto_integral_mul_of_l2_trace hv hφs hτ (hφs 0) hvlim
    (hφlim.mono_left nhdsWithin_le_nhds)
  let F : ℝ → ℝ := (Ioo 0 b).indicator
    (fun t => ∫ x, u (t, x) * φ (t, x) ∂μ)
  have hFeq (t : ℝ) : F t = ∫ x, v t x * φ (t, x) ∂μ := by
    by_cases ht : t ∈ Ioo 0 b <;> simp only [F, v, indicator_apply, ht, ite_true,
      ite_false, zero_mul, integral_zero]
  have hFlim : Tendsto F (𝓝[>] 0) (𝓝 (∫ x, τ x * φ (0, x) ∂μ)) := by
    simpa only [← hFeq] using hpair
  obtain ⟨B, hB⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hprod : Integrable (fun p => u p * φ p)
      ((volume.restrict (Ioo 0 b)).prod μ) :=
    (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hu).mul_bdd
      hφ.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  have hFi : Integrable F :=
    IntegrableOn.integrable_indicator
      (show IntegrableOn (fun t => ∫ x, u (t, x) * φ (t, x) ∂μ) (Ioo 0 b)
          (volume : Measure ℝ) from
        hprod.integral_prod_left) measurableSet_Ioo
  have hlim := tendsto_weighted_boundaryLayer_of_tendsto hFi hFlim hk hkc hks
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < b / 2))]
      with ε hε hεb
  change 0 < ε at hε
  change ε < b / 2 at hεb
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : k s = 0
  · simp only [hs, zero_mul]
  have hsJ := hks hs
  have hεs : ε * s ∈ Ioo 0 b := by
    constructor
    · exact mul_pos hε (lt_of_lt_of_le zero_lt_one hsJ.1)
    · have hh := mul_le_mul_of_nonneg_left hsJ.2 hε.le
      linarith
  simp only [F, indicator_of_mem hεs]

/-- The opposite oriented boundary layers cancel when the two actual cylinder
functions have the same L² trace. Here `uMinus (r,x)` denotes the lower function at
physical point `(-r,x)`, with positive inward distance `r`; the test is therefore
evaluated at `(-r,x)` on that side. The two cylinder heights can differ. -/
theorem tendsto_finiteCylinder_boundaryLayer_sub_zero
    {uPlus uMinus : ℝ × E → ℝ} {τ : E → ℝ} {bPlus bMinus : ℝ}
    (hbPlus : 0 < bPlus) (hbMinus : 0 < bMinus)
    (huPlus : MemLp uPlus 2 ((volume.restrict (Ioo 0 bPlus)).prod μ))
    (huMinus : MemLp uMinus 2 ((volume.restrict (Ioo 0 bMinus)).prod μ))
    (husPlus : ∀ t ∈ Ioo 0 bPlus, MemLp (fun x => uPlus (t, x)) 2 μ)
    (husMinus : ∀ t ∈ Ioo 0 bMinus, MemLp (fun x => uMinus (t, x)) 2 μ)
    (hτ : MemLp τ 2 μ)
    (htracePlus : Tendsto (fun t => eLpNorm (fun x => uPlus (t, x) - τ x) 2 μ)
      (𝓝[>] 0) (𝓝 0))
    (htraceMinus : Tendsto (fun t => eLpNorm (fun x => uMinus (t, x) - τ x) 2 μ)
      (𝓝[>] 0) (𝓝 0))
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {k : ℝ → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hks : Function.support k ⊆ Icc 1 2) :
    Tendsto (fun ε =>
      (∫ s, k s * ∫ x, uPlus (ε * s, x) * φ (ε * s, x) ∂μ) -
        ∫ s, k s * ∫ x, uMinus (ε * s, x) * φ (-(ε * s), x) ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  have hplus := tendsto_finiteCylinder_boundaryLayer hbPlus huPlus husPlus hτ htracePlus
    hφ hφc hk hkc hks
  let ψ : ℝ × E → ℝ := fun p => φ (-p.1, p.2)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_fst.neg.prodMk contDiff_snd)
  let e : ℝ × E ≃ₜ ℝ × E :=
    (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl E)
  have hψc : HasCompactSupport ψ := by
    exact hφc.comp_homeomorph e
  have hminus := tendsto_finiteCylinder_boundaryLayer hbMinus huMinus husMinus hτ htraceMinus
    hψ hψc hk hkc hks
  simpa only [ψ, neg_zero, sub_self] using hplus.sub hminus

end FiniteSpatialMeasure

end MeasureTheory

end

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-- Exact normalization of the actual product-cylinder layer. Integrability
and support of the fixed weight justify Fubini and removal of the interval
indicator. The spatial measure need only be s-finite. -/
theorem finiteCylinder_normalized_layer_eq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {F : ℝ × X → ℝ} {b ε : ℝ}
    (hF : Integrable F ((volume.restrict (Ioo 0 b)).prod μ))
    {k : ℝ → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hks : Function.support k ⊆ Icc 1 2) (hε : 0 < ε) (hεb : 2 * ε < b) :
    ε⁻¹ * (∫ p, F p * k (p.1 / ε)
      ∂(volume.restrict (Ioo 0 b)).prod μ) =
      ∫ s, k s * ∫ x, F (ε * s, x) ∂μ := by
  classical
  obtain ⟨B, hB⟩ := hkc.exists_bound_of_continuous hk
  have hki : AEStronglyMeasurable (fun p : ℝ × X => k (p.1 / ε))
      ((volume.restrict (Ioo 0 b)).prod μ) :=
    (hk.measurable.comp (measurable_fst.div_const ε)).aestronglyMeasurable
  have hprod : Integrable (fun p : ℝ × X => F p * k (p.1 / ε))
      ((volume.restrict (Ioo 0 b)).prod μ) :=
    hF.mul_bdd hki (Eventually.of_forall fun p => hB (p.1 / ε))
  let G : ℝ → ℝ := (Ioo 0 b).indicator (fun t => ∫ x, F (t, x) ∂μ)
  have hsplit : (∫ p, F p * k (p.1 / ε)
      ∂(volume.restrict (Ioo 0 b)).prod μ) =
      ∫ t, k (t / ε) * G t := by
    rw [integral_prod _ hprod]
    simp_rw [integral_mul_const]
    calc
      (∫ t in Ioo 0 b, (∫ x, F (t, x) ∂μ) * k (t / ε)) =
          ∫ t in Ioo 0 b, k (t / ε) * ∫ x, F (t, x) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => mul_comm _ _
      _ = ∫ t, (Ioo 0 b).indicator
          (fun t => k (t / ε) * ∫ x, F (t, x) ∂μ) t :=
        (integral_indicator measurableSet_Ioo).symm
      _ = ∫ t, k (t / ε) * G t := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by
          by_cases ht : t ∈ Ioo 0 b
          · simp only [G, indicator_of_mem ht]
          · simp only [G, indicator_of_notMem ht, mul_zero]
  rw [hsplit, normalized_boundaryLayer_eq hε]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    dsimp only
    by_cases hs : k s = 0
    · rw [hs, zero_mul, zero_mul]
    have hsJ := hks hs
    have hεs : ε * s ∈ Ioo 0 b := by
      refine ⟨mul_pos hε (lt_of_lt_of_le zero_lt_one hsJ.1), ?_⟩
      have hh := mul_le_mul_of_nonneg_left hsJ.2 hε.le
      linarith only [hh, hεb]
    rw [show G (ε * s) = ∫ x, F (ε * s, x) ∂μ by
      exact indicator_of_mem hεs _]

/-- A finite-cylinder function with its actual L2 trace has the corresponding
physical normalized flux limit. The L1 input required for Fubini is derived
from its joint L2 membership and the compact smooth test. -/
theorem tendsto_finiteCylinder_physical_boundaryLayer
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {u : ℝ × E → ℝ} {τ : E → ℝ} {b : ℝ} (hb : 0 < b)
    (hu : MemLp u 2 ((volume.restrict (Ioo 0 b)).prod μ))
    (hus : ∀ t ∈ Ioo 0 b, MemLp (fun x => u (t, x)) 2 μ)
    (hτ : MemLp τ 2 μ)
    (htrace : Tendsto (fun t => eLpNorm (fun x => u (t, x) - τ x) 2 μ)
      (𝓝[>] 0) (𝓝 0))
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {k : ℝ → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hks : Function.support k ⊆ Icc 1 2) :
    Tendsto (fun ε : ℝ => ε⁻¹ *
      (∫ p, u p * φ p * k (p.1 / ε)
        ∂(volume.restrict (Ioo 0 b)).prod μ))
      (𝓝[>] 0) (𝓝 ((∫ s, k s) * ∫ x, τ x * φ (0, x) ∂μ)) := by
  obtain ⟨B, hB⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hprod : Integrable (fun p => u p * φ p)
      ((volume.restrict (Ioo 0 b)).prod μ) :=
    (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hu).mul_bdd
      hφ.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  have hlim := tendsto_finiteCylinder_boundaryLayer hb hu hus hτ htrace
    hφ hφc hk hkc hks
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hb))] with ε hε hεb
  change 0 < ε at hε
  change ε < b / 2 at hεb
  exact (finiteCylinder_normalized_layer_eq hprod hk hkc hks hε
    (by linarith : 2 * ε < b)).symm

end MeasureTheory

end

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-- Transport the actual physical boundary flux through a measure-preserving
linear product chart, retaining the literal source function, test and trace. -/
theorem tendsto_euclideanCylinder_boundaryLayer
    {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict B)]
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin d))
    (he : MeasurePreserving e)
    {u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {τ : EuclideanSpace ℝ (Fin d) → ℝ} {b : ℝ} (hb : 0 < b)
    (hu : MemLp u 2 (volume.restrict (e ⁻¹' (Ioo 0 b ×ˢ B))))
    (hus : ∀ t ∈ Ioo 0 b,
      MemLp (fun x => u (e.symm (t, x))) 2 (volume.restrict B))
    (hτ : MemLp τ 2 (volume.restrict B))
    (htrace : Tendsto
      (fun t => eLpNorm (fun x => u (e.symm (t, x)) - τ x) 2 (volume.restrict B))
      (𝓝[>] 0) (𝓝 0))
    {φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {k : ℝ → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hks : Function.support k ⊆ Icc 1 2) :
    Tendsto (fun ε : ℝ => ε⁻¹ *
      (∫ x in e ⁻¹' (Ioo 0 b ×ˢ B), u x * φ x * k ((e x).1 / ε)))
      (𝓝[>] 0)
      (𝓝 ((∫ s, k s) * ∫ x in B, τ x * φ (e.symm (0, x)))) := by
  let ν := (volume.restrict (Ioo 0 b)).prod (volume.restrict B)
  have hν : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict
      (Ioo 0 b ×ˢ B) = ν := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have heR : MeasurePreserving e (volume.restrict (e ⁻¹' (Ioo 0 b ×ˢ B))) ν := by
    have h := he.restrict_preimage_emb e.toHomeomorph.measurableEmbedding
      (Ioo 0 b ×ˢ B)
    simpa only [hν] using h
  have hback : MeasurePreserving e.symm ν
      (volume.restrict (e ⁻¹' (Ioo 0 b ×ˢ B))) :=
    MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv heR
  have hup : MemLp (fun p => u (e.symm p)) 2 ν := by
    simpa only [Function.comp_def] using hu.comp_measurePreserving hback
  have hφp : ContDiff ℝ 1 (fun p => φ (e.symm p)) := hφ.comp e.symm.contDiff
  have hφpc : HasCompactSupport (fun p => φ (e.symm p)) :=
    hφc.comp_homeomorph e.symm.toHomeomorph
  have hlim := tendsto_finiteCylinder_physical_boundaryLayer hb hup hus hτ htrace
    hφp hφpc hk hkc hks
  have heq (ε : ℝ) :
      (∫ x in e ⁻¹' (Ioo 0 b ×ˢ B), u x * φ x * k ((e x).1 / ε)) =
      ∫ p, u (e.symm p) * φ (e.symm p) * k (p.1 / ε) ∂ν := by
    have h := heR.integral_comp e.toHomeomorph.measurableEmbedding
      (fun p => u (e.symm p) * φ (e.symm p) * k (p.1 / ε))
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
  apply hlim.congr'
  exact Eventually.of_forall fun ε => congrArg (fun z => ε⁻¹ * z) (heq ε).symm

end MeasureTheory

end
