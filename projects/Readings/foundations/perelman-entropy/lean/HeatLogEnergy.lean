/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Analysis.Integration.Integral.CompactSupportDerivative
import DifferentialGeometry.Geometry.Metric.Evaluation
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination

/-!
# A logarithmic heat comparison with exact Dirichlet energy cost

Test a positive solution of the static heat equation by the square of a fixed
smooth function on a closed manifold. Picone's identity supplies the sign and
the remainder. At the two time endpoints continuity suffices.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The pointwise Picone identity for the Riemannian gradient.
The test function can change sign. -/
-- BEGIN READER picone_gradient_identity
theorem picone_gradient_identity (g : SmoothRiemannianMetric I M)
    {f u : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hp : ∀ x, 0 < u x) (x : M) :
    let D := gradientFun g f x - (f x / u x) • gradientFun g u x
    g.inner x D D = g.inner x (gradientFun g f x) (gradientFun g f x) -
      g.inner x (gradientFun g (fun y => f y ^ 2 / u y) x) (gradientFun g u x) := by
  let w : M → ℝ := fun y => f y ^ 2 / u y
  have hw : ContMDiff I 𝓘(ℝ) ∞ w := by
    simpa only [w, div_eq_mul_inv, sq] using! (hf.mul hf).mul (hu.inv₀ fun y => (hp y).ne')
  have hid : (fun y => u y * w y) = fun y => f y * f y := by
    funext y
    dsimp only [w]
    field_simp [(hp y).ne']
  have he := congrArg (fun v => gradientFun g v x) hid
  rw [gradientFun_mul g (hu.mdifferentiable (by simp) x)
    (hw.mdifferentiable (by simp) x), gradientFun_mul_self g (hf.mdifferentiable (by simp) x)] at he
  have hc := congrArg (fun v => g.inner x v (gradientFun g u x)) he
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at hc
  dsimp only
  rw [map_sub (g.inner x), map_smul (g.inner x), sub_apply, smul_apply, smul_eq_mul]
  simp only [map_sub, map_smul, smul_eq_mul, g.symm x (gradientFun g u x) (gradientFun g f x)]
  dsimp only [w] at hc
  field_simp [(hp x).ne'] at hc ⊢
  linear_combination hc
-- END READER picone_gradient_identity
variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private theorem picone_dirichlet (g : SmoothRiemannianMetric I M)
    {f u : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hp : ∀ x, 0 < u x) :
    let D := fun x => gradientFun g f x - (f x / u x) • gradientFun g u x
    (∫ x, g.inner x (D x) (D x) ∂riemannianVolumeMeasure I M g) =
    (∫ x, g.inner x (gradientFun g f x) (gradientFun g f x) ∂riemannianVolumeMeasure I M g) +
    ∫ x, (f x ^ 2 / u x) * laplacian (LeviCivita g) g u x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hi {v w : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hw : ContMDiff I 𝓘(ℝ) ∞ w) :
      Integrable (fun x => g.inner x (gradientFun g v x) (gradientFun g w x)) μ :=
    (contMDiff_metric_inner g (gradG g ⟨v, hv⟩) (gradG g ⟨w, hw⟩)).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw : ContMDiff I 𝓘(ℝ) ∞ (fun y => f y ^ 2 / u y) := by
    simpa only [div_eq_mul_inv, sq] using! (hf.mul hf).mul (hu.inv₀ fun y => (hp y).ne')
  have hgreen := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
    g hw hu (HasCompactSupport.of_compactSpace _)
  dsimp only
  simp_rw [picone_gradient_identity g hf hu hp, laplacian_levi_eq g hu]
  rw [integral_sub (hi hf hf) (hi hw hu), sub_eq_add_neg]
  exact congrArg (fun z => _ + -z) hgreen |>.trans (by rw [neg_neg])

/-- Test the logarithmic change of a positive heat solution against a square.
Both integrals use the fixed Riemannian volume. The exact remainder is
integrable in time even without derivative hypotheses at the endpoints. -/
-- BEGIN READER integral_log_heat_energy
theorem integral_log_heat_energy (g : SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a ≤ b) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {u : ℝ → M → ℝ}
    (hc : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hs : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo a b ×ˢ univ))
    (hp : ∀ t ∈ Icc a b, ∀ x, 0 < u t x)
    (he : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (LeviCivita g) g (u t) x) t) :
    let μ := riemannianVolumeMeasure I M g
    let D := fun t x => gradientFun g f x - (f x / u t x) • gradientFun g (u t) x
    let Q := fun t => ∫ x, g.inner x (D t x) (D t x) ∂μ
    let A := ∫ x, f x ^ 2 * Real.log (u a x / u b x) ∂μ
    let E₀ := ∫ x, g.inner x (gradientFun g f x) (gradientFun g f x) ∂μ
    IntervalIntegrable Q volume a b ∧ A + (∫ t in a..b, Q t) = (b - a) * E₀ ∧
      A ≤ (b - a) * E₀ := by
  intro μ D Q A E₀
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let F := fun t x => f x ^ 2 * Real.log (u t x)
  let G := fun t x => f x ^ 2 / u t x * laplacian (LeviCivita g) g (u t) x
  have hpos : ∀ p ∈ Icc a b ×ˢ (univ : Set M), Function.uncurry u p ≠ 0 :=
    fun p h => (hp p.1 h.1 p.2).ne'
  have hsq : Continuous (fun p : ℝ × M => f p.2 ^ 2) := (hf.continuous.comp continuous_snd).pow 2
  have hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ) :=
    hsq.continuousOn.mul (hc.log hpos)
  have hsub : Ioo a b ×ˢ (univ : Set M) ⊆ Icc a b ×ˢ univ :=
    prod_mono Ioo_subset_Icc_self Subset.rfl
  have hL : ContinuousOn (fun p : ℝ × M => laplacian (LeviCivita g) g (u p.1) p.2)
      (Ioo a b ×ˢ univ) := by
    have hd : ContinuousOn (fun p : ℝ × M => deriv (fun t => u t p.2) p.1)
        (Ioo a b ×ˢ univ) := by
      intro p h
      exact (timeDeriv_smoothAt (hs.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds h))
        (m := (∞ : WithTop ℕ∞)) (by simp)).continuousAt.continuousWithinAt
    exact hd.congr (fun p h => (he p.1 h.1 p.2).deriv.symm)
  have hG : ContinuousOn (Function.uncurry G) (Ioo a b ×ˢ univ) :=
    (hsq.continuousOn.div (hc.mono hsub) (fun p h => hpos p (hsub h))).mul hL
  let J := fun t => (∫ x, F t x ∂μ) + t * E₀
  have hJ : ContinuousOn J (Icc a b) :=
    (continuousOn_integral_of_compact_support (μ := μ) isCompact_univ hF
      (fun _ _ _ hx => (hx (mem_univ _)).elim)).add
        (continuous_id.mul continuous_const).continuousOn
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt J (Q t) t := by
    have hdF (s : ℝ) (hs' : s ∈ Ioo a b) (x : M) :
        HasDerivAt (fun r => F r x) (G s x) s := by
      convert ((he s hs' x).log (hp s (Ioo_subset_Icc_self hs') x).ne').const_mul
        (f x ^ 2) using 1
      dsimp only [G]
      ring
    have hh := hasDerivAt_integral_of_compact_support (μ := μ) isOpen_Ioo isCompact_univ
      (fun _ _ _ hx => (hx (mem_univ _)).elim) (hF.mono hsub) hG hdF ht
    have hu : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
      contMDiffOn_univ.mp (hs.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (s := (univ : Set M)) (fun _ _ => ⟨ht, mem_univ _⟩))
    have hQ : Q t = E₀ + ∫ x, G t x ∂μ :=
      picone_dirichlet g hf hu (hp t (Ioo_subset_Icc_self ht))
    rw [hQ, add_comm]
    simpa only [one_mul] using! hh.add ((hasDerivAt_id' t).mul_const E₀)
  have hn (t : ℝ) : 0 ≤ Q t := by
    apply integral_nonneg
    intro x
    rcases eq_or_ne (D t x) 0 with h | h
    · simp [h]
    · exact (g.pos x _ h).le
  have hi : IntervalIntegrable Q volume a b := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := J) ?_ ?_ (fun t _ => hn t)
    · rwa [uIcc_of_le hab]
    · rwa [min_eq_left hab, max_eq_right hab]
  have hj := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hJ hd hi
  have hint (t : ℝ) (ht : t ∈ Icc a b) : Integrable (F t) μ := by
    have h : Continuous (F t) := hF.comp_continuous (f := fun x => (t, x))
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha : A = (∫ x, F a x ∂μ) - ∫ x, F b x ∂μ := by
    rw [← integral_sub (hint a (left_mem_Icc.mpr hab)) (hint b (right_mem_Icc.mpr hab))]
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.log_div (hp a (left_mem_Icc.mpr hab) x).ne'
      (hp b (right_mem_Icc.mpr hab) x).ne', mul_sub]
  have hq : A + (∫ t in a..b, Q t) = (b - a) * E₀ := by
    rw [ha, hj]
    dsimp only [J]
    ring
  exact ⟨hi, hq, (le_add_of_nonneg_right (intervalIntegral.integral_nonneg hab
    (fun t _ => hn t))).trans_eq hq⟩
-- END READER integral_log_heat_energy

/-- A spatially varying upper bound for the final heat density gives a
weighted logarithmic Sobolev estimate for the initial density. -/
-- BEGIN READER weighted_log_sobolev_of_heat_bound
theorem weighted_log_sobolev_of_heat_bound (g : SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a ≤ b) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {u : ℝ → M → ℝ}
    (hc : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hs : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Ioo a b ×ˢ univ))
    (hp : ∀ t ∈ Icc a b, ∀ x, 0 < u t x)
    (he : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (LeviCivita g) g (u t) x) t)
    (hi : ∀ x, u a x = f x ^ 2)
    {V : M → ℝ} (hv : Continuous V) (hvpos : ∀ x, 0 < V x)
    (hb : ∀ x, u b x * V x ≤ 1) :
    (∫ x, f x ^ 2 * Real.log (f x ^ 2 * V x) ∂riemannianVolumeMeasure I M g) ≤
    (b - a) * ∫ x, g.inner x (gradientFun g f x) (gradientFun g f x)
      ∂riemannianVolumeMeasure I M g := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hfa (x : M) : 0 < f x ^ 2 := (hi x) ▸ hp a (left_mem_Icc.mpr hab) x
  have hfb := hp b (right_mem_Icc.mpr hab)
  have hcu (r : ℝ) (hr : r ∈ Icc a b) : Continuous (u r) :=
    hc.comp_continuous (f := fun x => (r, x))
      (continuous_const.prodMk continuous_id) (fun _ => ⟨hr, mem_univ _⟩)
  have hcf := hf.continuous.pow 2
  have h1 := hcf.mul ((hcf.mul hv).log fun x => (mul_pos (hfa x) (hvpos x)).ne')
  have h2 := hcf.mul (((hcu a (left_mem_Icc.mpr hab)).div
    (hcu b (right_mem_Icc.mpr hab)) (fun x => (hfb x).ne')).log
      (fun x => (div_pos (hp a (left_mem_Icc.mpr hab) x) (hfb x)).ne'))
  refine le_trans ?_ (integral_log_heat_energy g hab hf hc hs hp he).2.2
  refine integral_mono
    (h1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
  intro x
  dsimp only
  rw [hi x, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (hfa x).le
  apply Real.log_le_log (mul_pos (hfa x) (hvpos x))
  apply mul_le_mul_of_nonneg_left _ (hfa x).le
  rw [inv_eq_one_div]
  exact (le_div_iff₀ (hfb x)).mpr (by simpa [mul_comm] using hb x)
-- END READER weighted_log_sobolev_of_heat_bound

end DifferentialGeometry.Analysis.Parabolic
