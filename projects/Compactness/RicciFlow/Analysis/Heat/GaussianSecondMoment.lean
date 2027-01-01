/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian
import DifferentialGeometry.Analysis.Integration.Integral.Laplacian
import RicciFlow.MeasureTheory.MetricVariance.Moments

/-!
# Second moments of backward heat solutions and the dimension bound

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 9.18 (arXiv 2008.09298v2, `Prop_H_dim_bound`): an `H`-concentrated metric flow has
`dim x ≤ H / 4` at every regular point. After a blow-up at a regular point the proof reduces to
the Euclidean statement proved here. Let `v ≥ 0` be a `C²` solution of the backward heat
equation `∂ₜ v + Δ v = 0` on `(-∞, 0) × E` with `∫ v_t = 1` and `Var(v_t) ≤ H |t|` for every
`t < 0`. Then `4 n ≤ H`, where `n = dim E`.

Bamler identifies `v` with the Gaussian backward heat kernel, which needs a Widder-type
uniqueness theorem. We avoid it: integration against truncations of `‖x - z‖²` shows that the
second moment about any point decreases at the exact rate `2n`, so the variance
`Var(v_t) = ∫∫ ‖x - y‖² v_t(x) v_t(y)` equals `Var(v_{t'}) + 4n (t' - t)` for `t ≤ t' < 0`.
Letting `t' → 0` gives `Var(v_t) ≥ 4n |t|`. The mean is not needed for this step; its
constancy is recorded separately.

The variance is the repository's `metricVariance ν ν` of `ν = v_t dμ`, Bamler's
`Var(ν) = ∫∫ d² dν dν` (arXiv 2008.09298v2, `Def_Variance`); it equals `2 ∫ ‖x - m‖² dν` for the
mean `m`. Example 3.48 (`Ex_Rn_Gaussian`, `metricVariance_gaussianHeatMeasure`) gives `4n |t|`
for the Gaussian, so the bound is sharp (see `GaussianSecondMomentExamples`).

Throughout, `μ` is any additive Haar measure on a finite-dimensional real inner product space
`E` and `Δ` is Mathlib's Laplacian. The intermediate results are stated on a time window
`(a, b)` with joint `C²` regularity on `(a, b) × E`, and the variance lower bound reads
`Var(v_t) ≥ 4n (b - t)`. So a blow-up limit that exists only on a bounded window `(a, 0)`
already gives the dimension bound. Finite second moments are a hypothesis of the intermediate
results; in the dimension bound they follow from the variance bound. No decay of derivatives is
assumed, because the truncations have compact support.

Main results:
* `laplacian_comp_norm_sub_sq`: `Δ G(‖x - a‖²) = 2n G' + 4 ‖x - a‖² G''`.
* `hasDerivAt_integral_mul_of_backward_heat`: the weak form
  `d/dt ∫ φ v_t = -∫ Δφ v_t` for compactly supported `C²` test functions `φ`.
* `integral_norm_sub_sq_mul_eq_of_backward_heat`: the second-moment identity
  `∫ ‖x - z‖² v_{t₁} = ∫ ‖x - z‖² v_{t₂} + 2n (t₂ - t₁)`, and
  `hasDerivAt_integral_norm_sub_sq_mul_of_backward_heat`: `d/dt ∫ ‖x - z‖² v_t = -2n`.
* `integral_smul_eq_of_backward_heat`: the mean `∫ v_t(x) x` is constant.
* `metricVariance_withDensity_eq_add_of_backward_heat`:
  `Var(v_{t₁}) = Var(v_{t₂}) + 4n (t₂ - t₁)`, and
  `ofReal_le_metricVariance_withDensity_of_backward_heat`: `Var(v_t) ≥ 4n (b - t)`.
* `four_mul_finrank_le_of_backward_heat_variance_bound_Ioo`: `4n ≤ H` from a window `(a, b)`;
  `four_mul_finrank_le_of_backward_heat_variance_bound`: `4n ≤ H` on `(-∞, 0)`; and
  `n_le_of_backward_heat_variance_bound`: `n ≤ H / 4` on `ℝⁿ = EuclideanSpace ℝ (Fin n)`.
-/

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology Laplacian RealInnerProductSpace ContDiff

noncomputable section

namespace RicciFlow.Analysis.Heat

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Laplacian of a radial function `x ↦ G (‖x - a‖²)` is
`2 n G'(‖x - a‖²) + 4 ‖x - a‖² G''(‖x - a‖²)`, where `n` is the dimension. -/
theorem laplacian_comp_norm_sub_sq {G : ℝ → ℝ} (a x : E)
    (hG : ContDiffAt ℝ 2 G (‖x - a‖ ^ 2)) :
    Δ (fun y => G (‖y - a‖ ^ 2)) x =
      2 * Module.finrank ℝ E * deriv G (‖x - a‖ ^ 2) +
        4 * ‖x - a‖ ^ 2 * deriv (deriv G) (‖x - a‖ ^ 2) := by
  have hf : ContDiffAt ℝ 2 (fun y : E => ‖y - a‖ ^ 2) x :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
  have hfd : ∀ w, fderiv ℝ (fun y : E => ‖y - a‖ ^ 2) x w = 2 * ⟪x - a, w⟫ := by
    intro w
    have h : HasFDerivAt (fun y : E => ‖y - a‖ ^ 2) _ x := ((hasFDerivAt_id x).sub_const a).norm_sq
    rw [h.fderiv]
    simp [inner_sub_left]
  have hΔf : Δ (fun y : E => ‖y - a‖ ^ 2) x = 2 * Module.finrank ℝ E := by
    have hfa : (fun y : E => ‖y - a‖ ^ 2) = fun y => ‖a - y‖ ^ 2 := by
      funext y
      rw [norm_sub_rev]
    rw [hfa, DifferentialGeometry.Analysis.laplacian_comp_const_sub (fun y : E => ‖y‖ ^ 2),
      InnerProductSpace.laplacian_norm_sq]
  have hG1 : ∀ s h : ℝ, fderiv ℝ G s h = h * deriv G s := by
    intro s h
    simp
  have hG2 : ∀ s h k : ℝ, fderiv ℝ (fderiv ℝ G) s h k = h * k * deriv (deriv G) s := by
    intro s h k
    have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) G s (![h, k] : Fin 2 → ℝ)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [← h2, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_succ,
      iteratedDeriv_one]
    simp [Fin.prod_univ_two]
  have h := hf.laplacian_comp (g := G) hG
  change Δ (G ∘ fun y : E => ‖y - a‖ ^ 2) x = _
  rw [h, hG1, hΔf]
  simp_rw [hG2, hfd]
  have hb := (stdOrthonormalBasis ℝ E).sum_inner_mul_inner (x - a) (x - a)
  rw [real_inner_self_eq_norm_sq] at hb
  have hsum : ∑ i, 2 * ⟪x - a, stdOrthonormalBasis ℝ E i⟫ *
      (2 * ⟪x - a, stdOrthonormalBasis ℝ E i⟫) * deriv (deriv G) (‖x - a‖ ^ 2) =
      4 * ‖x - a‖ ^ 2 * deriv (deriv G) (‖x - a‖ ^ 2) := by
    rw [← hb, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (x - a) (stdOrthonormalBasis ℝ E i)]
    ring
  rw [hsum]

end Radial

/-! ### The truncation profile -/

/-- The cutoff `u ↦ smoothTransition (2 - u)`, equal to `1` for `u ≤ 1` and to `0` for
`u ≥ 2`. -/
private def cutoff (u : ℝ) : ℝ := Real.smoothTransition (2 - u)

/-- The truncated identity `Φ(u) = u χ(u)`: equal to `u` for `u ≤ 1` and to `0` for
`u ≥ 2`. -/
private def profile (u : ℝ) : ℝ := u * cutoff u

/-- The profile is smooth. -/
private lemma contDiff_profile {n : ℕ∞} : ContDiff ℝ n profile :=
  contDiff_id.mul ((Real.smoothTransition.contDiff (n := n)).comp
    (contDiff_const.sub contDiff_id))

/-- The profile is the identity on `(-∞, 1]`. -/
private lemma profile_eq_self {u : ℝ} (hu : u ≤ 1) : profile u = u := by
  simp [profile, cutoff, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - u)]

/-- The profile vanishes on `[2, ∞)`. -/
private lemma profile_eq_zero {u : ℝ} (hu : 2 ≤ u) : profile u = 0 := by
  simp [profile, cutoff, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - u ≤ 0)]

/-- The profile is nonnegative on `[0, ∞)`. -/
private lemma profile_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ profile u :=
  mul_nonneg hu (Real.smoothTransition.nonneg _)

/-- The profile is at most the identity on `[0, ∞)`. -/
private lemma profile_le {u : ℝ} (hu : 0 ≤ u) : profile u ≤ u :=
  (mul_le_of_le_one_right hu (Real.smoothTransition.le_one _))

/-- The derivative of the profile is `1` on `(-∞, 1)`. -/
private lemma deriv_profile_of_lt {u : ℝ} (hu : u < 1) : deriv profile u = 1 := by
  have h : profile =ᶠ[𝓝 u] id :=
    (eventually_lt_nhds hu).mono fun y hy => profile_eq_self hy.le
  rw [h.deriv_eq, deriv_id]

/-- The second derivative of the profile vanishes on `(-∞, 1)`. -/
private lemma deriv_deriv_profile_of_lt {u : ℝ} (hu : u < 1) :
    deriv (deriv profile) u = 0 := by
  have h : deriv profile =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
    (eventually_lt_nhds hu).mono fun y hy => deriv_profile_of_lt hy
  rw [h.deriv_eq, deriv_const]

/-- The derivative of the profile vanishes on `(2, ∞)`. -/
private lemma deriv_profile_of_gt {u : ℝ} (hu : 2 < u) : deriv profile u = 0 := by
  have h : profile =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
    (eventually_gt_nhds hu).mono fun y hy => profile_eq_zero hy.le
  rw [h.deriv_eq, deriv_const]

/-- The second derivative of the profile vanishes on `(2, ∞)`. -/
private lemma deriv_deriv_profile_of_gt {u : ℝ} (hu : 2 < u) :
    deriv (deriv profile) u = 0 := by
  have h : deriv profile =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
    (eventually_gt_nhds hu).mono fun y hy => deriv_profile_of_gt hy
  rw [h.deriv_eq, deriv_const]

/-- The radial Laplacian of the profile in dimension `d`: `2 d Φ'(u) + 4 u Φ''(u)`. -/
private def profileLap (d u : ℝ) : ℝ := 2 * d * deriv profile u + 4 * u * deriv (deriv profile) u

/-- The radial Laplacian of the profile is continuous. -/
private lemma continuous_profileLap (d : ℝ) : Continuous (profileLap d) := by
  have h1 := (contDiff_infty_iff_deriv.mp (contDiff_profile (n := ⊤))).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2
  exact (continuous_const.mul h1.continuous).add
    ((continuous_const.mul continuous_id).mul h2.continuous)

/-- The radial Laplacian of the profile is bounded on `[0, ∞)` and is `2 d` up to `O(u)`. -/
private lemma exists_bound_profileLap (d : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u, 0 ≤ u →
      |profileLap d u| ≤ C ∧ |profileLap d u - 2 * d| ≤ C * u := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (continuous_profileLap d).continuousOn
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0 ⟨le_rfl, by norm_num⟩)
  have hbd : ∀ u, 0 ≤ u → |profileLap d u| ≤ C₀ := by
    intro u hu
    rcases le_or_gt u 2 with h | h
    · simpa [Real.norm_eq_abs] using hC₀ u ⟨hu, h⟩
    · simp [profileLap, deriv_profile_of_gt h, deriv_deriv_profile_of_gt h, hC₀0]
  refine ⟨C₀ + 2 * |d|, by positivity, fun u hu => ⟨?_, ?_⟩⟩
  · linarith [hbd u hu, abs_nonneg d]
  · rcases lt_or_ge u 1 with h | h
    · simp only [profileLap, deriv_profile_of_lt h, deriv_deriv_profile_of_lt h]
      have : 0 ≤ (C₀ + 2 * |d|) * u := by positivity
      simpa using this
    · calc |profileLap d u - 2 * d| ≤ |profileLap d u| + |2 * d| := abs_sub _ _
        _ ≤ C₀ + 2 * |d| := by rw [abs_mul, abs_two]; linarith [hbd u hu]
        _ ≤ (C₀ + 2 * |d|) * u := le_mul_of_one_le_right (by positivity) h

/-! ### Truncated second-moment test functions -/

section TestFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The truncation `ψ_{ε,a}(x) = ε⁻¹ Φ(ε ‖x - a‖²)` of `‖x - a‖²`. -/
private def testFn (ε : ℝ) (a x : E) : ℝ := ε⁻¹ * profile (ε * ‖x - a‖ ^ 2)

omit [FiniteDimensional ℝ E] in
/-- The truncations are smooth. -/
private lemma contDiff_testFn (ε : ℝ) (a : E) : ContDiff ℝ 2 (testFn ε a) :=
  contDiff_const.mul ((contDiff_profile (n := 2)).comp
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))))

/-- The truncations have compact support. -/
private lemma hasCompactSupport_testFn {ε : ℝ} (hε : 0 < ε) (a : E) :
    HasCompactSupport (testFn ε a) := by
  refine HasCompactSupport.intro (isCompact_closedBall a (1 + 2 / ε)) fun x hx => ?_
  have hr : 1 + 2 / ε < ‖x - a‖ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have h1 : 1 + 2 / ε ≤ ‖x - a‖ ^ 2 := by
    have : 0 < 2 / ε := by positivity
    nlinarith
  have h2 : 2 ≤ ε * ‖x - a‖ ^ 2 := by
    have : ε * (2 / ε) = 2 := by field_simp
    nlinarith
  simp [testFn, profile_eq_zero h2]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The truncations are nonnegative. -/
private lemma testFn_nonneg {ε : ℝ} (hε : 0 < ε) (a x : E) : 0 ≤ testFn ε a x :=
  mul_nonneg (inv_nonneg.mpr hε.le) (profile_nonneg (by positivity))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The truncations lie below `‖x - a‖²`. -/
private lemma testFn_le {ε : ℝ} (hε : 0 < ε) (a x : E) : testFn ε a x ≤ ‖x - a‖ ^ 2 := by
  have h := profile_le (u := ε * ‖x - a‖ ^ 2) (by positivity)
  calc testFn ε a x ≤ ε⁻¹ * (ε * ‖x - a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hε.le)
    _ = ‖x - a‖ ^ 2 := by field_simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The truncation is exact where `ε ‖x - a‖² ≤ 1`. -/
private lemma testFn_eq {ε : ℝ} (hε : 0 < ε) {a x : E} (h : ε * ‖x - a‖ ^ 2 ≤ 1) :
    testFn ε a x = ‖x - a‖ ^ 2 := by
  rw [testFn, profile_eq_self h]
  field_simp

/-- The Laplacian of the truncation is the profile Laplacian at `ε ‖x - a‖²`. -/
private lemma laplacian_testFn {ε : ℝ} (hε : ε ≠ 0) (a x : E) :
    Δ (testFn ε a) x = profileLap (Module.finrank ℝ E) (ε * ‖x - a‖ ^ 2) := by
  set G : ℝ → ℝ := fun s => ε⁻¹ * profile (ε * s) with hG
  have hGc : ContDiff ℝ 2 G :=
    contDiff_const.mul ((contDiff_profile (n := 2)).comp (contDiff_const.mul contDiff_id))
  have hd1 : deriv G = fun s => deriv profile (ε * s) := by
    funext s
    rw [hG, deriv_const_mul_field']
    dsimp only
    rw [deriv_comp_mul_left, smul_eq_mul]
    field_simp
  have hd2 : ∀ s, deriv (deriv G) s = ε * deriv (deriv profile) (ε * s) := by
    intro s
    rw [hd1, deriv_comp_mul_left, smul_eq_mul]
  have h := laplacian_comp_norm_sub_sq (G := G) a x hGc.contDiffAt
  change Δ (fun y => G (‖y - a‖ ^ 2)) x = _
  rw [h, hd2, hd1, profileLap]
  ring

end TestFunction

/-- A nonnegative density of integral `1` defines a probability measure. -/
private lemma isProbabilityMeasure_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x ∂ν = 1) :
    IsProbabilityMeasure (ν.withDensity fun x => ENNReal.ofReal (f x)) := by
  have hfi : Integrable f ν := Integrable.of_integral_ne_zero (by rw [hf1]; norm_num)
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0), hf1, ENNReal.ofReal_one]

/-! ### The weak form of the backward heat equation -/

section BackwardHeat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {v : ℝ → E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A `C²` function on `(a, b) × E` is `C²` on each time slice in `(a, b)`. -/
private lemma contDiff_slice {a b : ℝ} (hv : ContDiffOn ℝ 2 (uncurry v) (Ioo a b ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo a b) : ContDiff ℝ 2 (v t) :=
  contDiffOn_univ.mp (hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun x _ => ⟨ht, mem_univ x⟩)

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a `C²` solution of the backward heat equation the Laplacian, which is minus the time
derivative, is jointly continuous on `(a, b) × E`. -/
private lemma continuousOn_laplacian_slice {a b : ℝ}
    (hv : ContDiffOn ℝ 2 (uncurry v) (Ioo a b ×ˢ univ))
    (hheat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => v s x) (-Δ (v t) x) t) :
    ContinuousOn (fun p : ℝ × E => Δ (v p.1) p.2) (Ioo a b ×ˢ univ) := by
  have hU : IsOpen (Ioo a b ×ˢ (univ : Set E)) := isOpen_Ioo.prod isOpen_univ
  have hc := ((hv.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply
    (continuousOn_const (c := ((1 : ℝ), (0 : E))))).neg
  refine hc.congr fun p hp => ?_
  obtain ⟨s, x⟩ := p
  have hd : DifferentiableAt ℝ (uncurry v) (s, x) :=
    (hv.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have h0 : HasDerivAt (fun s' : ℝ => (s', x)) ((1 : ℝ), (0 : E)) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
  have h1 : HasDerivAt (uncurry v ∘ fun s' : ℝ => (s', x))
      (fderiv ℝ (uncurry v) (s, x) (1, 0)) s :=
    hd.hasFDerivAt.comp_hasDerivAt s h0
  have h2 := (hheat s hp.1 x).unique h1
  change Δ (v s) x = -(fderiv ℝ (uncurry v) (s, x) (1, 0))
  rw [← h2, neg_neg]

/-- **Weak form of the backward heat equation.** Let `v` be `C²` on `(a, b) × E` and solve
`∂ₜ v + Δ v = 0` there. For a compactly supported `C²` test function `φ` and `t ∈ (a, b)`,
`d/dt ∫ φ v_t dμ = -∫ Δφ v_t dμ`. -/
theorem hasDerivAt_integral_mul_of_backward_heat {a b : ℝ}
    (hv : ContDiffOn ℝ 2 (uncurry v) (Ioo a b ×ˢ univ))
    (hheat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => v s x) (-Δ (v t) x) t)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) {t : ℝ}
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, φ x * v s x ∂μ) (-∫ x, Δ φ x * v t x ∂μ) t := by
  have hdt := continuousOn_laplacian_slice hv hheat
  set δ := min (t - a) (b - t) / 2 with hδ
  have hδpos : 0 < δ := half_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
  have hball : Metric.closedBall t δ ⊆ Ioo a b := fun s hs => by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs
    have h1 : δ < t - a := by linarith [min_le_left (t - a) (b - t), ht.1]
    have h2 : δ < b - t := by linarith [min_le_right (t - a) (b - t), ht.2]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hK : IsCompact (Metric.closedBall t δ ×ˢ tsupport φ) :=
    (isCompact_closedBall t δ).prod hφc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hdt.mono (prod_mono hball (subset_univ _)))
  have hΔt : Continuous fun x => Δ (v t) x :=
    hdt.comp_continuous (f := fun x : E => (t, x)) (continuous_const.prodMk continuous_id)
      fun x => ⟨ht, mem_univ x⟩
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x => φ x * v s x) μ :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs =>
      (hφ.continuous.mul (contDiff_slice hv hs).continuous).aestronglyMeasurable
  have hint : Integrable (fun x => φ x * v t x) μ :=
    (hφ.continuous.mul (contDiff_slice hv ht).continuous).integrable_of_hasCompactSupport
      hφc.mul_right
  have hmeas' : AEStronglyMeasurable (fun x => φ x * -Δ (v t) x) μ :=
    (hφ.continuous.mul hΔt.neg).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t δ, ‖φ x * -Δ (v s) x‖ ≤ ‖φ x‖ * C :=
    ae_of_all _ fun x s hs => by
      by_cases hx : x ∈ tsupport φ
      · rw [norm_mul, norm_neg]
        exact mul_le_mul_of_nonneg_left
          (hC (s, x) ⟨Metric.ball_subset_closedBall hs, hx⟩) (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hx]
  have hbint : Integrable (fun x => ‖φ x‖ * C) μ :=
    (hφ.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport
      hφc.norm.mul_right
  have hdiff : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t δ,
      HasDerivAt (fun s => φ x * v s x) (φ x * -Δ (v s) x) s :=
    ae_of_all _ fun x s hs =>
      (hheat s (hball (Metric.ball_subset_closedBall hs)) x).const_mul (φ x)
  have hF := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t hδpos) hmeas hint hmeas' hbound hbint hdiff
  have hgreen := DifferentialGeometry.Analysis.integral_smul_laplacian_eq_integral_laplacian_smul
    (μ := μ) hφ hφc fun x _ => (contDiff_slice hv ht).contDiffAt
  simp only [smul_eq_mul] at hgreen
  convert hF.2 using 1
  simp only [mul_neg, integral_neg, hgreen]

/-! ### The second-moment identity -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Finite second moments about the origin give finite second moments about every point. -/
private lemma integrable_norm_sub_sq_mul {f : E → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∫ x, f x ∂μ = 1) (hm : Integrable (fun x => ‖x‖ ^ 2 * f x) μ) (a : E) :
    Integrable (fun x => ‖x - a‖ ^ 2 * f x) μ := by
  have hfi : Integrable f μ := Integrable.of_integral_ne_zero (by rw [hf1]; norm_num)
  refine Integrable.mono' ((hm.const_mul 2).add (hfi.const_mul (2 * ‖a‖ ^ 2)))
    (((continuous_id.sub continuous_const).norm.pow 2).mul hf).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have hx : ‖x - a‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x a) 2, sq_nonneg (‖x‖ - ‖a‖)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 x))]
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_right hx (hf0 x)]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The truncated moments converge to the second moment as the truncation parameter tends to
`0`. -/
private lemma tendsto_integral_testFn_mul {f : E → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    {a : E} (hm : Integrable (fun x => ‖x - a‖ ^ 2 * f x) μ) :
    Tendsto (fun ε => ∫ x, testFn ε a x * f x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, ‖x - a‖ ^ 2 * f x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun ε =>
      ((contDiff_testFn ε a).continuous.mul hf).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ae_of_all _ fun x => ?_) hm
    (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (testFn_nonneg hε a x) (hf0 x))]
    exact mul_le_mul_of_nonneg_right (testFn_le hε a x) (hf0 x)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (‖x - a‖ ^ 2 + 1))]
      with ε hε
    have h1 : ε * (‖x - a‖ ^ 2 + 1) < 1 := by
      have := hε.2
      rwa [lt_div_iff₀ (by positivity)] at this
    rw [testFn_eq hε.1 (by nlinarith [hε.1])]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Integrals of the profile Laplacian against a probability density: the uniform bound and
the comparison with `2 d`. -/
private lemma abs_integral_profileLap_le {f : E → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∫ x, f x ∂μ = 1) {a : E} (hm : Integrable (fun x => ‖x - a‖ ^ 2 * f x) μ)
    {d C ε : ℝ} (hε : 0 < ε)
    (hC : ∀ u, 0 ≤ u → |profileLap d u| ≤ C ∧ |profileLap d u - 2 * d| ≤ C * u) :
    |∫ x, profileLap d (ε * ‖x - a‖ ^ 2) * f x ∂μ| ≤ C ∧
      |∫ x, profileLap d (ε * ‖x - a‖ ^ 2) * f x ∂μ - 2 * d| ≤
        C * ε * ∫ x, ‖x - a‖ ^ 2 * f x ∂μ := by
  have hfi : Integrable f μ := Integrable.of_integral_ne_zero (by rw [hf1]; norm_num)
  have hcont : Continuous fun x => profileLap d (ε * ‖x - a‖ ^ 2) :=
    (continuous_profileLap d).comp
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  have hu : ∀ x, 0 ≤ ε * ‖x - a‖ ^ 2 := fun x => by positivity
  have hint : Integrable (fun x => profileLap d (ε * ‖x - a‖ ^ 2) * f x) μ :=
    Integrable.mono' (hfi.const_mul C) (hcont.mul hf).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
        exact mul_le_mul_of_nonneg_right (hC _ (hu x)).1 (hf0 x))
  constructor
  · calc |∫ x, profileLap d (ε * ‖x - a‖ ^ 2) * f x ∂μ| ≤ ∫ x, C * f x ∂μ := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (hfi.const_mul C) (ae_of_all _ fun x => ?_)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
          exact mul_le_mul_of_nonneg_right (hC _ (hu x)).1 (hf0 x)
      _ = C := by rw [integral_const_mul, hf1, mul_one]
  · have hsplit : ∫ x, profileLap d (ε * ‖x - a‖ ^ 2) * f x ∂μ - 2 * d =
        ∫ x, (profileLap d (ε * ‖x - a‖ ^ 2) - 2 * d) * f x ∂μ := by
      simp_rw [sub_mul]
      rw [integral_sub hint (hfi.const_mul _), integral_const_mul, hf1, mul_one]
    rw [hsplit, ← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hm.const_mul _) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
    calc |profileLap d (ε * ‖x - a‖ ^ 2) - 2 * d| * f x ≤ C * (ε * ‖x - a‖ ^ 2) * f x :=
          mul_le_mul_of_nonneg_right (hC _ (hu x)).2 (hf0 x)
      _ = C * ε * (‖x - a‖ ^ 2 * f x) := by ring

/-- **Second-moment identity.** Let `v ≥ 0` be `C²` on `(a, b) × E` and solve the backward heat
equation `∂ₜ v + Δ v = 0` there, with `∫ v_t dμ = 1` and finite second moments
`∫ ‖x‖² v_t dμ` for every `t ∈ (a, b)`. Then for every center `z` and `a < t₁ ≤ t₂ < b`,
`∫ ‖x - z‖² v_{t₁} dμ = ∫ ‖x - z‖² v_{t₂} dμ + 2 n (t₂ - t₁)`, where `n` is the dimension.
That is, `d/dt ∫ ‖x - z‖² v_t dμ = -2n`. -/
theorem integral_norm_sub_sq_mul_eq_of_backward_heat {a b : ℝ}
    (hv : ContDiffOn ℝ 2 (uncurry v) (Ioo a b ×ˢ univ))
    (hheat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => v s x) (-Δ (v t) x) t)
    (hpos : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ v t x) (hmass : ∀ t ∈ Ioo a b, ∫ x, v t x ∂μ = 1)
    (hmom : ∀ t ∈ Ioo a b, Integrable (fun x => ‖x‖ ^ 2 * v t x) μ) (z : E) {t₁ t₂ : ℝ}
    (ht₁ : a < t₁) (h₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < b) :
    ∫ x, ‖x - z‖ ^ 2 * v t₁ x ∂μ =
      ∫ x, ‖x - z‖ ^ 2 * v t₂ x ∂μ + 2 * Module.finrank ℝ E * (t₂ - t₁) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  set M : ℝ → ℝ := fun t => ∫ x, ‖x - z‖ ^ 2 * v t x ∂μ with hM
  set F : ℝ → ℝ → ℝ := fun ε t => ∫ x, testFn ε z x * v t x ∂μ with hF
  set D : ℝ → ℝ → ℝ := fun ε t => ∫ x, profileLap n (ε * ‖x - z‖ ^ 2) * v t x ∂μ with hD
  obtain ⟨C, hC0, hC⟩ := exists_bound_profileLap n
  have hsub : Icc t₁ t₂ ⊆ Ioo a b := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcont : ∀ t ∈ Ioo a b, Continuous (v t) := fun t ht =>
    (contDiff_slice hv ht).continuous
  have hmomZ : ∀ t ∈ Ioo a b, Integrable (fun x => ‖x - z‖ ^ 2 * v t x) μ := fun t ht =>
    integrable_norm_sub_sq_mul (hcont t ht) (hpos t ht) (hmass t ht) (hmom t ht) z
  have hderiv : ∀ ε, 0 < ε → ∀ t ∈ Ioo a b, HasDerivAt (F ε) (-D ε t) t := by
    intro ε hε t ht
    have h := hasDerivAt_integral_mul_of_backward_heat (μ := μ) hv hheat
      (contDiff_testFn ε z) (hasCompactSupport_testFn hε z) ht
    simp_rw [laplacian_testFn hε.ne'] at h
    exact h
  have hlim : ∀ t ∈ Ioo a b, Tendsto (fun ε => F ε t) (𝓝[>] 0) (𝓝 (M t)) := fun t ht =>
    tendsto_integral_testFn_mul (hcont t ht) (hpos t ht) (hmomZ t ht)
  have hDb : ∀ ε, 0 < ε → ∀ t ∈ Ioo a b, |D ε t| ≤ C ∧ |D ε t - 2 * n| ≤ C * ε * M t :=
    fun ε hε t ht => abs_integral_profileLap_le (hcont t ht) (hpos t ht) (hmass t ht)
      (hmomZ t ht) hε hC
  -- Step 1: the second moment is bounded on `[t₁, t₂]`.
  have hstep1 : ∀ t ∈ Icc t₁ t₂, M t ≤ M t₂ + C * (t₂ - t₁) := by
    intro t ht
    have hst : Icc t t₂ ⊆ Ioo a b := fun s hs => hsub ⟨ht.1.trans hs.1, hs.2⟩
    have hle : ∀ ε, 0 < ε → |F ε t₂ - F ε t| ≤ C * (t₂ - t) := by
      intro ε hε
      have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := F ε) (f' := fun s => -D ε s)
        (C := C) (a := t) (b := t₂)
        (fun s hs => (hderiv ε hε s (hst hs)).hasDerivWithinAt)
        (fun s hs => by
          rw [norm_neg, Real.norm_eq_abs]
          exact (hDb ε hε s (hst (Ico_subset_Icc_self hs))).1)
        t₂ ⟨ht.2, le_rfl⟩
      rwa [Real.norm_eq_abs] at h
    have hlim2 : Tendsto (fun ε => |F ε t₂ - F ε t|) (𝓝[>] 0) (𝓝 |M t₂ - M t|) :=
      ((hlim t₂ (hsub ⟨h₁₂, le_rfl⟩)).sub (hlim t (hsub ht))).abs
    have h3 := le_of_tendsto hlim2 (eventually_nhdsWithin_of_forall fun ε hε => hle ε hε)
    have h4 : C * (t₂ - t) ≤ C * (t₂ - t₁) := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hC0
    linarith [neg_abs_le (M t₂ - M t)]
  -- Step 2: the corrected truncated moments are almost constant.
  set B := M t₂ + C * (t₂ - t₁) with hB
  have hstep2 : ∀ ε, 0 < ε →
      |(F ε t₂ + 2 * n * t₂) - (F ε t₁ + 2 * n * t₁)| ≤ C * ε * B * (t₂ - t₁) := by
    intro ε hε
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun s => F ε s + 2 * n * s) (f' := fun s => -D ε s + 2 * n)
      (C := C * ε * B) (a := t₁) (b := t₂)
      (fun s hs => by
        have h1 := (hderiv ε hε s (hsub hs)).add ((hasDerivAt_id' s).const_mul (2 * n))
        rw [mul_one] at h1
        exact h1.hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs, show -D ε s + 2 * n = -(D ε s - 2 * n) by ring, abs_neg]
        calc |D ε s - 2 * n| ≤ C * ε * M s := (hDb ε hε s (hsub (Ico_subset_Icc_self hs))).2
          _ ≤ C * ε * B := mul_le_mul_of_nonneg_left (hstep1 s (Ico_subset_Icc_self hs))
            (by positivity))
      t₂ ⟨h₁₂, le_rfl⟩
    rwa [Real.norm_eq_abs] at h
  have hlimL : Tendsto (fun ε => |(F ε t₂ + 2 * n * t₂) - (F ε t₁ + 2 * n * t₁)|) (𝓝[>] 0)
      (𝓝 |(M t₂ + 2 * n * t₂) - (M t₁ + 2 * n * t₁)|) :=
    (((hlim t₂ (hsub ⟨h₁₂, le_rfl⟩)).add_const _).sub
      ((hlim t₁ (hsub ⟨le_rfl, h₁₂⟩)).add_const _)).abs
  have hlimR : Tendsto (fun ε => C * ε * B * (t₂ - t₁)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => C * ε * B * (t₂ - t₁)) (𝓝 0) (𝓝 (C * 0 * B * (t₂ - t₁))) :=
      ((continuous_const.mul continuous_id).mul continuous_const |>.mul
        continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have h0 := le_of_tendsto_of_tendsto hlimL hlimR (eventually_nhdsWithin_of_forall hstep2)
  have h00 := abs_nonpos_iff.mp h0
  change M t₁ = M t₂ + 2 * n * (t₂ - t₁)
  linarith

/-- **Second-moment derivative formula.** Under the hypotheses of
`integral_norm_sub_sq_mul_eq_of_backward_heat`, `d/dt ∫ ‖x - z‖² v_t dμ = -2n` at every
`t ∈ (a, b)`. -/
theorem hasDerivAt_integral_norm_sub_sq_mul_of_backward_heat {a b : ℝ}
    (hv : ContDiffOn ℝ 2 (uncurry v) (Ioo a b ×ˢ univ))
    (hheat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => v s x) (-Δ (v t) x) t)
    (hpos : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ v t x) (hmass : ∀ t ∈ Ioo a b, ∫ x, v t x ∂μ = 1)
    (hmom : ∀ t ∈ Ioo a b, Integrable (fun x => ‖x‖ ^ 2 * v t x) μ) (z : E) {t : ℝ}
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, ‖x - z‖ ^ 2 * v s x ∂μ) (-2 * Module.finrank ℝ E) t := by
  set M : ℝ → ℝ := fun s => ∫ x, ‖x - z‖ ^ 2 * v s x ∂μ with hM
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  have hlin : ∀ s ∈ Ioo a b, M s = M t + 2 * n * (t - s) := by
    intro s hs
    rcases le_total s t with h | h
    · exact integral_norm_sub_sq_mul_eq_of_backward_heat hv hheat hpos hmass hmom z hs.1 h ht.2
    · have := integral_norm_sub_sq_mul_eq_of_backward_heat hv hheat hpos hmass hmom z ht.1 h hs.2
      change M t = M s + 2 * n * (s - t) at this
      linarith
  have haff : HasDerivAt (fun s => M t + 2 * n * (t - s)) (-2 * n) t := by
    have h := (((hasDerivAt_id' t).const_sub t).const_mul (2 * n)).const_add (M t)
    convert h using 1
    ring
  exact haff.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hlin)

omit [μ.IsAddHaarMeasure] in
/-- A probability density with finite second moment has a finite first moment. -/
private lemma integrable_smul_self {f : E → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∫ x, f x ∂μ = 1) (hm : Integrable (fun x => ‖x‖ ^ 2 * f x) μ) :
    Integrable (fun x => f x • x) μ := by
  have hfi : Integrable f μ := Integrable.of_integral_ne_zero (by rw [hf1]; norm_num)
  refine Integrable.mono' (hfi.add hm) (hf.smul continuous_id).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0 x), Pi.add_apply]
  nlinarith [hf0 x, sq_nonneg (‖x‖ - 1), norm_nonneg x]

omit [μ.IsAddHaarMeasure] in
/-- Expansion of the second moment about `a` through the first moment. -/
private lemma integral_norm_sub_sq_mul_eq_sub {f : E → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x ∂μ = 1)
    (hm : Integrable (fun x => ‖x‖ ^ 2 * f x) μ) (a : E) :
    ∫ x, ‖x - a‖ ^ 2 * f x ∂μ =
      ∫ x, ‖x‖ ^ 2 * f x ∂μ - 2 * ⟪a, ∫ x, f x • x ∂μ⟫ + ‖a‖ ^ 2 := by
  have hfi : Integrable f μ := Integrable.of_integral_ne_zero (by rw [hf1]; norm_num)
  have h1 := integrable_smul_self hf hf0 hf1 hm
  have hpt : (fun x => ‖x - a‖ ^ 2 * f x) =
      fun x => ‖x‖ ^ 2 * f x - 2 * ⟪a, f x • x⟫ + ‖a‖ ^ 2 * f x := by
    funext x
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm]
    ring
  have hA : Integrable (fun x => 2 * ⟪a, f x • x⟫) μ := (h1.const_inner a).const_mul 2
  have hB : Integrable (fun x => ‖x‖ ^ 2 * f x - 2 * ⟪a, f x • x⟫) μ := hm.sub hA
  rw [hpt, integral_add hB (hfi.const_mul _), integral_sub hm hA, integral_const_mul,
    integral_const_mul, integral_inner h1, hf1, mul_one]

/-- **Constancy of the mean.** Under the hypotheses of
`integral_norm_sub_sq_mul_eq_of_backward_heat`, the mean `∫ v_t(x) x dμ(x)` does not depend on
`t ∈ (a, b)`. -/
theorem integral_smul_eq_of_backward_heat {a b : ℝ}
    (hv : ContDiffOn ℝ 2 (uncurry v) (Ioo a b ×ˢ univ))
    (hheat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => v s x) (-Δ (v t) x) t)
    (hpos : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ v t x) (hmass : ∀ t ∈ Ioo a b, ∫ x, v t x ∂μ = 1)
    (hmom : ∀ t ∈ Ioo a b, Integrable (fun x => ‖x‖ ^ 2 * v t x) μ) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) :
    ∫ x, v t₁ x • x ∂μ = ∫ x, v t₂ x • x ∂μ := by
  wlog h : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this ht₂ ht₁ (le_of_not_ge h)).symm
  have hcont : ∀ t ∈ Ioo a b, Continuous (v t) := fun t ht =>
    (contDiff_slice hv ht).continuous
  have hexp := fun t (ht : t ∈ Ioo a b) =>
    integral_norm_sub_sq_mul_eq_sub (hcont t ht) (hpos t ht) (hmass t ht) (hmom t ht)
  set m₁ := ∫ x, v t₁ x • x ∂μ
  set m₂ := ∫ x, v t₂ x • x ∂μ
  have key : ∀ z : E, ⟪z, m₁⟫ = ⟪z, m₂⟫ := by
    intro z
    have hz := integral_norm_sub_sq_mul_eq_of_backward_heat hv hheat hpos hmass hmom z ht₁.1 h
      ht₂.2
    have h0 := integral_norm_sub_sq_mul_eq_of_backward_heat hv hheat hpos hmass hmom 0 ht₁.1 h
      ht₂.2
    simp only [sub_zero] at h0
    rw [hexp t₁ ht₁, hexp t₂ ht₂] at hz
    linarith
  have h2 := key (m₁ - m₂)
  rw [← sub_eq_zero, ← inner_sub_right, real_inner_self_eq_norm_sq] at h2
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))

/-! ### Variance of the density measures -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Second moments of a density measure, as extended integrals of squared distance. -/
private lemma lintegral_edist_sq_withDensity {f : E → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (a : E) :
    ∫⁻ x, edist a x ^ 2 ∂(μ.withDensity fun x => ENNReal.ofReal (f x)) =
      ∫⁻ x, ENNReal.ofReal (‖x - a‖ ^ 2 * f x) ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul μ hf.measurable.ennreal_ofReal
    (measurable_edist_right.pow_const 2)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [edist_dist, dist_eq_norm, norm_sub_rev, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (hf0 x), mul_comm]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- With a finite second moment, the extended second moment is the real one. -/
private lemma lintegral_edist_sq_withDensity_eq_ofReal {f : E → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) {a : E} (hm : Integrable (fun x => ‖x - a‖ ^ 2 * f x) μ) :
    ∫⁻ x, edist a x ^ 2 ∂(μ.withDensity fun x => ENNReal.ofReal (f x)) =
      ENNReal.ofReal (∫ x, ‖x - a‖ ^ 2 * f x ∂μ) := by
  rw [lintegral_edist_sq_withDensity hf hf0 a,
    ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hf0 x))]

/-- **Variance identity.** Under the hypotheses of
`integral_norm_sub_sq_mul_eq_of_backward_heat`, the variances of the probability measures
`v_t dμ` satisfy `Var(v_{t₁} dμ) = Var(v_{t₂} dμ) + 4 n (t₂ - t₁)` for `a < t₁ ≤ t₂ < b`.
Here `Var(ν) = ∫∫ ‖x - y‖² dν dν` is Bamler's variance (`metricVariance ν ν`). -/
theorem metricVariance_withDensity_eq_add_of_backward_heat {a b : ℝ}
    (hv : ContDiffOn ℝ 2 (uncurry v) (Ioo a b ×ˢ univ))
    (hheat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => v s x) (-Δ (v t) x) t)
    (hpos : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ v t x) (hmass : ∀ t ∈ Ioo a b, ∫ x, v t x ∂μ = 1)
    (hmom : ∀ t ∈ Ioo a b, Integrable (fun x => ‖x‖ ^ 2 * v t x) μ) {t₁ t₂ : ℝ}
    (ht₁ : a < t₁) (h₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < b) :
    metricVariance (μ.withDensity fun x => ENNReal.ofReal (v t₁ x))
        (μ.withDensity fun x => ENNReal.ofReal (v t₁ x)) =
      metricVariance (μ.withDensity fun x => ENNReal.ofReal (v t₂ x))
          (μ.withDensity fun x => ENNReal.ofReal (v t₂ x)) +
        ENNReal.ofReal (4 * Module.finrank ℝ E * (t₂ - t₁)) := by
  have hI₁ : t₁ ∈ Ioo a b := ⟨ht₁, by linarith⟩
  have hI₂ : t₂ ∈ Ioo a b := ⟨by linarith, ht₂⟩
  set μ₁ := μ.withDensity fun x => ENNReal.ofReal (v t₁ x) with hμ₁
  set μ₂ := μ.withDensity fun x => ENNReal.ofReal (v t₂ x) with hμ₂
  have : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_withDensity_ofReal (hpos t₁ hI₁) (hmass t₁ hI₁)
  have : IsProbabilityMeasure μ₂ :=
    isProbabilityMeasure_withDensity_ofReal (hpos t₂ hI₂) (hmass t₂ hI₂)
  set c := ENNReal.ofReal (2 * Module.finrank ℝ E * (t₂ - t₁)) with hc
  have hcont : ∀ t ∈ Ioo a b, Continuous (v t) := fun t ht =>
    (contDiff_slice hv ht).continuous
  have hmomZ : ∀ t ∈ Ioo a b, ∀ z : E, Integrable (fun x => ‖x - z‖ ^ 2 * v t x) μ :=
    fun t ht z => integrable_norm_sub_sq_mul (hcont t ht) (hpos t ht) (hmass t ht) (hmom t ht) z
  have hpt : ∀ z : E, ∫⁻ x, edist z x ^ 2 ∂μ₁ = ∫⁻ x, edist z x ^ 2 ∂μ₂ + c := by
    intro z
    rw [hμ₁, hμ₂, lintegral_edist_sq_withDensity_eq_ofReal (hcont t₁ hI₁) (hpos t₁ hI₁)
      (hmomZ t₁ hI₁ z), lintegral_edist_sq_withDensity_eq_ofReal (hcont t₂ hI₂) (hpos t₂ hI₂)
      (hmomZ t₂ hI₂ z), integral_norm_sub_sq_mul_eq_of_backward_heat hv hheat hpos hmass hmom z
      ht₁ h₁₂ ht₂, ENNReal.ofReal_add (integral_nonneg fun x =>
        mul_nonneg (sq_nonneg _) (hpos t₂ hI₂ x)) (by positivity)]
  have key : ∀ ν : Measure E, IsProbabilityMeasure ν →
      ∫⁻ y, ∫⁻ x, edist y x ^ 2 ∂μ₁ ∂ν = ∫⁻ y, ∫⁻ x, edist y x ^ 2 ∂μ₂ ∂ν + c := by
    intro ν hν
    simp_rw [hpt]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have h1 : metricVariance μ₁ μ₁ = metricVariance μ₁ μ₂ + c := key μ₁ inferInstance
  have h2 : metricVariance μ₂ μ₁ = metricVariance μ₂ μ₂ + c := key μ₂ inferInstance
  rw [h1, metricVariance_comm μ₁ μ₂, h2, add_assoc, hc,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

/-- **Variance lower bound.** Under the hypotheses of
`integral_norm_sub_sq_mul_eq_of_backward_heat`, `Var(v_t dμ) ≥ 4 n (b - t)` for every
`t ∈ (a, b)`. -/
theorem ofReal_le_metricVariance_withDensity_of_backward_heat {a b : ℝ}
    (hv : ContDiffOn ℝ 2 (uncurry v) (Ioo a b ×ˢ univ))
    (hheat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => v s x) (-Δ (v t) x) t)
    (hpos : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ v t x) (hmass : ∀ t ∈ Ioo a b, ∫ x, v t x ∂μ = 1)
    (hmom : ∀ t ∈ Ioo a b, Integrable (fun x => ‖x‖ ^ 2 * v t x) μ) {t : ℝ}
    (ht : t ∈ Ioo a b) :
    ENNReal.ofReal (4 * Module.finrank ℝ E * (b - t)) ≤
      metricVariance (μ.withDensity fun x => ENNReal.ofReal (v t x))
        (μ.withDensity fun x => ENNReal.ofReal (v t x)) := by
  have hlim : Tendsto (fun s => ENNReal.ofReal (4 * Module.finrank ℝ E * (s - t))) (𝓝[<] b)
      (𝓝 (ENNReal.ofReal (4 * Module.finrank ℝ E * (b - t)))) := by
    have h : Tendsto (fun s : ℝ => 4 * (Module.finrank ℝ E : ℝ) * (s - t)) (𝓝 b)
        (𝓝 (4 * Module.finrank ℝ E * (b - t))) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).tendsto b
    exact ENNReal.tendsto_ofReal (h.mono_left nhdsWithin_le_nhds)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
  rw [metricVariance_withDensity_eq_add_of_backward_heat hv hheat hpos hmass hmom ht.1 hs.1.le
    hs.2]
  exact le_add_self

omit [μ.IsAddHaarMeasure] in
/-- A finite variance of the density measure gives a finite second moment. -/
private lemma integrable_norm_sq_mul_of_metricVariance_ne_top {f : E → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x ∂μ = 1)
    (hvar : metricVariance (μ.withDensity fun x => ENNReal.ofReal (f x))
      (μ.withDensity fun x => ENNReal.ofReal (f x)) ≠ ⊤) :
    Integrable (fun x => ‖x‖ ^ 2 * f x) μ := by
  have := isProbabilityMeasure_withDensity_ofReal hf0 hf1
  have h := metricVariance_dirac_left_ne_top_of_self_ne_top _ hvar 0
  rw [metricVariance_dirac_left, lintegral_edist_sq_withDensity hf hf0 0] at h
  simp only [sub_zero] at h
  refine ⟨((continuous_norm.pow 2).mul hf).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hf0 x))]
  exact lt_top_iff_ne_top.mpr h

/-- **Dimension bound from a variance bound on a time window.** Let `v ≥ 0` be `C²` on
`(a, b) × E` and solve the backward heat equation `∂ₜ v + Δ v = 0` there, with `∫ v_t dμ = 1`
and `Var(v_t dμ) ≤ H (b - t)` for every `t ∈ (a, b)`. Then `4 n ≤ H`, where `n` is the dimension
of `E`. Finite second moments follow from the variance bound; no further decay is assumed. -/
theorem four_mul_finrank_le_of_backward_heat_variance_bound_Ioo {a b : ℝ} (hab : a < b)
    {H : ℝ≥0} (hv : ContDiffOn ℝ 2 (uncurry v) (Ioo a b ×ˢ univ))
    (hpos : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ v t x)
    (hheat : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => v s x) (-Δ (v t) x) t)
    (hmass : ∀ t ∈ Ioo a b, ∫ x, v t x ∂μ = 1)
    (hvar : ∀ t ∈ Ioo a b, metricVariance (μ.withDensity fun x => ENNReal.ofReal (v t x))
      (μ.withDensity fun x => ENNReal.ofReal (v t x)) ≤ ENNReal.ofReal (H * (b - t))) :
    4 * (Module.finrank ℝ E : ℝ) ≤ H := by
  have hmom : ∀ t ∈ Ioo a b, Integrable (fun x => ‖x‖ ^ 2 * v t x) μ := fun t ht =>
    integrable_norm_sq_mul_of_metricVariance_ne_top (contDiff_slice hv ht).continuous
      (hpos t ht) (hmass t ht) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hvar t ht))
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have h := (ofReal_le_metricVariance_withDensity_of_backward_heat hv hheat hpos hmass hmom
    hm).trans (hvar _ hm)
  have hpos' : 0 < b - (a + b) / 2 := by linarith
  have h' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg H.coe_nonneg hpos'.le)).mp h
  nlinarith

/-- **Dimension bound from a variance bound (Bamler, Prop. 9.18).** Let `v ≥ 0` be `C²` on
`(-∞, 0) × E` and solve the backward heat equation `∂ₜ v + Δ v = 0`, with `∫ v_t dμ = 1` and
`Var(v_t dμ) ≤ H |t|` for every `t < 0`. Then `4 n ≤ H`, where `n` is the dimension of `E`.
Finite second moments follow from the variance bound; no further decay is assumed. Only the
hypotheses on some window `(a, 0)` are used
(`four_mul_finrank_le_of_backward_heat_variance_bound_Ioo`). -/
theorem four_mul_finrank_le_of_backward_heat_variance_bound {H : ℝ≥0}
    (hv : ContDiffOn ℝ 2 (uncurry v) (Iio 0 ×ˢ univ))
    (hpos : ∀ t < 0, ∀ x, 0 ≤ v t x)
    (hheat : ∀ t < 0, ∀ x, HasDerivAt (fun s => v s x) (-Δ (v t) x) t)
    (hmass : ∀ t < 0, ∫ x, v t x ∂μ = 1)
    (hvar : ∀ t < 0, metricVariance (μ.withDensity fun x => ENNReal.ofReal (v t x))
      (μ.withDensity fun x => ENNReal.ofReal (v t x)) ≤ ENNReal.ofReal (H * |t|)) :
    4 * (Module.finrank ℝ E : ℝ) ≤ H :=
  four_mul_finrank_le_of_backward_heat_variance_bound_Ioo (a := -1) (b := 0) (by norm_num)
    (hv.mono (prod_mono Ioo_subset_Iio_self subset_rfl)) (fun t ht => hpos t ht.2)
    (fun t ht => hheat t ht.2) (fun t ht => hmass t ht.2) fun t ht => by
      rw [zero_sub, ← abs_of_neg ht.2]
      exact hvar t ht.2

end BackwardHeat

/-- **Bamler, Prop. 9.18, Euclidean step.** Let `v ≥ 0` be `C²` on `(-∞, 0) × ℝⁿ` and solve the
backward heat equation `∂ₜ v + Δ v = 0`, with `∫ v_t dx = 1` and `Var(v_t dx) ≤ H |t|` for every
`t < 0`. Then `n ≤ H / 4`. -/
theorem n_le_of_backward_heat_variance_bound {n : ℕ} {H : ℝ≥0}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiffOn ℝ 2 (uncurry v) (Iio 0 ×ˢ univ))
    (hpos : ∀ t < 0, ∀ x, 0 ≤ v t x)
    (hheat : ∀ t < 0, ∀ x, HasDerivAt (fun s => v s x) (-Δ (v t) x) t)
    (hmass : ∀ t < 0, ∫ x, v t x = 1)
    (hvar : ∀ t < 0, metricVariance (volume.withDensity fun x => ENNReal.ofReal (v t x))
      (volume.withDensity fun x => ENNReal.ofReal (v t x)) ≤ ENNReal.ofReal (H * |t|)) :
    (n : ℝ) ≤ H / 4 := by
  have h := four_mul_finrank_le_of_backward_heat_variance_bound hv hpos hheat hmass hvar
  rw [finrank_euclideanSpace_fin] at h
  linarith

end RicciFlow.Analysis.Heat
