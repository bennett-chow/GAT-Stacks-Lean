/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.EuclideanFlowLine
import RicciFlow.Bamler.MetricFlow.Concentration

/-!
# The Euclidean metric flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Example 3.48
(arXiv 2008.09298v2, `Ex_Rn_Gaussian`), with Definition 3.1 (metric flows and the Gaussian
regularization law (6)), Lemma 3.3 (the restricted law, `MetricFlow.ofRestrictedGaussianLaw`) and
Definitions 3.21 and 3.22 (`H`-concentration, `MetricFlow.IsHConcentrated`).

The metric flow of the constant Ricci flow on `ℝⁿ = EuclideanSpace ℝ (Fin n)` has the backward
heat kernels `ν_{x,t;s} = (4π(t - s))^{-n/2} exp(-|x - ·|²/(4(t - s))) dvol = N(x, 2(t - s) I)` of
the heat equation `∂ₜu = Δu`, and the point mass at `s = t`.

Main results:
* `lipschitzWith_gaussianQuantileReal_heat`: the Gaussian regularization law for Euclidean heat
  kernels on any finite-dimensional real inner product space, in the restricted form of Lemma 3.3.
  Along the direction `e` of two given points the standard Gaussian splits into an independent
  orthogonal part and a real Gaussian multiple of `e` (`stdGaussian_eq_map_prod_unit`). The line
  law of `EuclideanFlowLine.lean` handles the multiple of `e`, and the mixture lemma
  `lipschitzWith_gaussianQuantileReal_integral` integrates out the orthogonal part.
* `restrictedGaussianLaw_euclideanKernel`, `gaussianRegularizationLaw_euclideanKernel`: the
  restricted law of Lemma 3.3 and the full law (6) for the Euclidean heat kernels.
* `euclideanFlow n I`: the Euclidean metric flow over an arbitrary set of times `I`.
* `metricVariance_euclideanFlow_kernel`: `Var(ν_{x;s}, ν_{y;s}) = |x - y|² + 4n(t - s)`, and in
  particular `Var(ν_{x;s}) = 4n(t - s)` (`metricVariance_euclideanFlow_kernel_self`).
* `euclideanFlow_isHConcentrated_iff`: if `I` contains two distinct times, the Euclidean flow is
  `H`-concentrated if and only if `H ≥ 4n`. If `I` has at most one time, every `H` works
  (`euclideanFlow_isHConcentrated` covers `H ≥ 4n` for every `I`).

Euclidean products of general metric flows are not metric flows (the counterexample in
`ProductGaussianCounterexample.lean`), so the law on `ℝⁿ` uses the Gaussian structure directly.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace Bamler

section GaussianLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Gaussian regularization law for Euclidean heat kernels (Bakry–Ledoux).** If `f` is
`T^{-1/2}`-Lipschitz with `T > 0`, then `x ↦ K(∫ Φ(f) dN(x, 2τ I))` is `(τ + T)^{-1/2}`-Lipschitz.
Along each direction `e` the standard Gaussian splits into an independent orthogonal part and a
real Gaussian multiple of `e`. The line law handles the second factor and the mixture lemma
integrates out the first. -/
theorem lipschitzWith_gaussianQuantileReal_heat {T : ℝ≥0} (hT : 0 < T) {f : E → ℝ}
    (hf : LipschitzWith (NNReal.sqrt T)⁻¹ f) (τ : ℝ≥0) :
    LipschitzWith (NNReal.sqrt (τ + T))⁻¹
      fun x => gaussianQuantileReal (∫ y, gaussianProfile (f y) ∂gaussianHeatMeasure τ x) := by
  have hΦ := continuous_gaussianProfile
  have hfc := hf.continuous
  set c := Real.sqrt (2 * τ) with hc
  have hheat (x : E) : ∫ y, gaussianProfile (f y) ∂gaussianHeatMeasure τ x =
      ∫ z, gaussianProfile (f (x + c • z)) ∂stdGaussian E :=
    integral_gaussianHeatMeasure τ x
      ((by fun_prop : Continuous fun y => gaussianProfile (f y)).aestronglyMeasurable)
  simp_rw [hheat]
  refine LipschitzWith.of_dist_le_mul fun x' x => ?_
  rcases eq_or_ne x' x with rfl | hne
  · simp
  set d := ‖x' - x‖ with hd_def
  have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set e := d⁻¹ • (x' - x) with he_def
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd.ne']
  have hx' : x' = x + d • e := by
    rw [he_def, smul_smul, mul_inv_cancel₀ hd.ne', one_smul, add_sub_cancel]
  -- the slices of the heat evolution along `e`
  set G : ℝ → E → ℝ := fun y w => gaussianQuantileReal (∫ r, gaussianProfile
    (f (x + c • (w - ⟪e, w⟫ • e) + (y + c * r) • e)) ∂gaussianReal 0 1) with hG
  have hdecomp (y : ℝ) : ∫ z, gaussianProfile (f (x + y • e + c • z)) ∂stdGaussian E =
      ∫ w, gaussianProfile (G y w) ∂stdGaussian E := by
    conv_lhs => rw [← stdGaussian_eq_map_prod_unit he]
    rw [integral_map (by fun_prop) (by fun_prop), integral_prod _
      (integrable_gaussianProfile_comp _ (by fun_prop))]
    congr with w
    rw [hG]
    dsimp only
    rw [gaussianProfile_gaussianQuantileReal (integral_gaussianProfile_mem_Ioo _ (by fun_prop))]
    congr with r
    congr 2
    simp only [smul_add, add_smul, smul_smul]
    abel
  have hlipG (w : E) : LipschitzWith (NNReal.sqrt (τ + T))⁻¹ fun y => G y w := by
    set φ : ℝ → ℝ := fun y => f (x + c • (w - ⟪e, w⟫ • e) + y • e) with hφ_def
    have hφ : LipschitzWith (NNReal.sqrt T)⁻¹ φ := by
      have h1 : LipschitzWith 1 fun y : ℝ => x + c • (w - ⟪e, w⟫ • e) + y • e := by
        refine LipschitzWith.of_dist_le_mul fun y y' => ?_
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he]
        simp
      have h2 := hf.comp h1
      rw [mul_one] at h2
      exact h2
    have := lipschitzWith_lineHeatProfile hT hφ τ
    convert this using 2 with y
    rw [lineHeatProfile_eq_integral_gaussianReal_one τ hφ.continuous.measurable]
  have hmeasG (y : ℝ) : Measurable (G y) := by
    have hcont : Continuous fun p : E × ℝ =>
        gaussianProfile (f (x + c • (p.1 - ⟪e, p.1⟫ • e) + (y + c * p.2) • e)) := by fun_prop
    exact measurable_gaussianQuantileReal.comp
      (hcont.stronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 1)).measurable
  have hL := lipschitzWith_gaussianQuantileReal_integral (stdGaussian E) hlipG hmeasG
  have hdist := hL.dist_le_mul d 0
  rw [← hdecomp, ← hdecomp, zero_smul, add_zero, ← hx'] at hdist
  rwa [Real.dist_eq d 0, sub_zero, abs_of_pos hd, hd_def, ← dist_eq_norm] at hdist

end GaussianLaw

section Flow

variable (n : ℕ) (I : Set ℝ)

/-- The backward heat kernels of the constant Ricci flow on `ℝⁿ`: for `s ≤ t`,
`ν_{x,t;s} = N(x, 2(t - s) I)`, the heat kernel of `∂ₜu = Δu`. At `s = t` it is the point mass. -/
def euclideanKernel (s t : I) (_ : s ≤ t) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  gaussianHeatKernel (Real.toNNReal ((t : ℝ) - s))

/-- The Euclidean heat kernels are Markov kernels. -/
instance (s t : I) (hst : s ≤ t) : IsMarkovKernel (euclideanKernel n I s t hst) := by
  unfold euclideanKernel
  infer_instance

/-- The rows of the Euclidean kernels are the heat measures `N(x, 2(t - s) I)`. -/
theorem euclideanKernel_apply (s t : I) (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanKernel n I s t hst x = gaussianHeatMeasure (Real.toNNReal ((t : ℝ) - s)) x := rfl

/-- Equal-time Euclidean kernels are the identity. -/
theorem euclideanKernel_refl (t : I) : euclideanKernel n I t t le_rfl = Kernel.id := by
  simp [euclideanKernel, gaussianHeatKernel_zero]

/-- The Euclidean kernels reproduce: Chapman–Kolmogorov. -/
theorem euclideanKernel_comp (r s t : I) (hrs : r ≤ s) (hst : s ≤ t) :
    euclideanKernel n I r s hrs ∘ₖ euclideanKernel n I s t hst =
      euclideanKernel n I r t (hrs.trans hst) := by
  unfold euclideanKernel
  rw [gaussianHeatKernel_comp, ← Real.toNNReal_add (sub_nonneg.2 (Subtype.coe_le_coe.2 hrs))
    (sub_nonneg.2 (Subtype.coe_le_coe.2 hst))]
  congr 2
  ring

/-- The Euclidean heat kernels satisfy the restricted Gaussian law of journal Lemma 3.3. -/
theorem restrictedGaussianLaw_euclideanKernel :
    RestrictedGaussianLaw (Slice := fun _ : I => EuclideanSpace ℝ (Fin n))
      (euclideanKernel n I) := by
  intro s t hst T hT f hf
  refine ⟨fun x => gaussianQuantileReal
    (∫ y, gaussianProfile (f y) ∂euclideanKernel n I s t hst.le x), ?_, fun x => ?_⟩
  · exact lipschitzWith_gaussianQuantileReal_heat hT hf _
  · exact (gaussianProfile_gaussianQuantileReal
      (integral_gaussianProfile_mem_Ioo _ hf.continuous.measurable)).symm

/-- The full Gaussian regularization law of journal Definition 3.1(6) for the Euclidean heat
kernels, including zero initial parameter and the constant alternative (via Lemma 3.3). -/
theorem gaussianRegularizationLaw_euclideanKernel :
    GaussianRegularizationLaw (Slice := fun _ : I => EuclideanSpace ℝ (Fin n))
      (euclideanKernel n I) :=
  (restrictedGaussianLaw_euclideanKernel n I).full

/-- **The Euclidean metric flow** (journal Example 3.48): the metric flow of the constant Ricci flow
on `ℝⁿ` over any set of times `I`, with every slice `ℝⁿ` and heat kernels `N(x, 2(t - s) I)`. -/
def euclideanFlow : MetricFlow.{0} I :=
  MetricFlow.ofRestrictedGaussianLaw (fun _ => EuclideanSpace ℝ (Fin n)) (euclideanKernel n I)
    (euclideanKernel_refl n I) (euclideanKernel_comp n I)
    (restrictedGaussianLaw_euclideanKernel n I)

/-- Every slice of the Euclidean flow is `ℝⁿ`. -/
theorem euclideanFlow_slice (t : I) :
    (euclideanFlow n I).Slice t = EuclideanSpace ℝ (Fin n) := rfl

/-- The kernels of the Euclidean flow are the Euclidean heat kernels. -/
theorem euclideanFlow_kernel (s t : I) (hst : s ≤ t) :
    (euclideanFlow n I).kernel s t hst = euclideanKernel n I s t hst := rfl

/-- **Variance of the Euclidean heat kernels**: `Var(ν_{x;s}, ν_{y;s}) = |x - y|² + 4n(t - s)`. -/
theorem metricVariance_euclideanFlow_kernel (s t : I) (hst : s ≤ t)
    (x y : (euclideanFlow n I).Slice t) :
    metricVariance ((euclideanFlow n I).kernel s t hst x) ((euclideanFlow n I).kernel s t hst y) =
      edist x y ^ 2 + ENNReal.ofReal (4 * n * ((t : ℝ) - s)) := by
  have h := metricVariance_gaussianHeatMeasure (E := EuclideanSpace ℝ (Fin n))
    (Real.toNNReal ((t : ℝ) - s)) x y
  rwa [finrank_euclideanSpace_fin,
    Real.coe_toNNReal _ (sub_nonneg.2 (Subtype.coe_le_coe.2 hst))] at h

/-- Each Euclidean heat kernel has variance `4n(t - s)`. -/
theorem metricVariance_euclideanFlow_kernel_self (s t : I) (hst : s ≤ t)
    (x : (euclideanFlow n I).Slice t) :
    metricVariance ((euclideanFlow n I).kernel s t hst x) ((euclideanFlow n I).kernel s t hst x) =
      ENNReal.ofReal (4 * n * ((t : ℝ) - s)) := by
  rw [metricVariance_euclideanFlow_kernel, edist_self]
  simp

/-- The Euclidean flow is `H`-concentrated whenever `H ≥ 4n`. -/
theorem euclideanFlow_isHConcentrated {H : ℝ≥0} (hH : (4 * n : ℝ) ≤ H) :
    (euclideanFlow n I).IsHConcentrated H := by
  intro s t hst x y
  rw [metricVariance_euclideanFlow_kernel]
  gcongr
  exact sub_nonneg.2 (Subtype.coe_le_coe.2 hst)

/-- **Journal Example 3.48.** Over a time set containing two distinct times, the Euclidean flow on
`ℝⁿ` is `H`-concentrated if and only if `H ≥ 4n`. -/
theorem euclideanFlow_isHConcentrated_iff (hI : ∃ s ∈ I, ∃ t ∈ I, s < t) {H : ℝ≥0} :
    (euclideanFlow n I).IsHConcentrated H ↔ (4 * n : ℝ) ≤ H := by
  refine ⟨fun h => ?_, euclideanFlow_isHConcentrated n I⟩
  obtain ⟨s, hs, t, ht, hst⟩ := hI
  let z : (euclideanFlow n I).Slice ⟨t, ht⟩ := (0 : EuclideanSpace ℝ (Fin n))
  have hv := h ⟨s, hs⟩ ⟨t, ht⟩ hst.le z z
  rw [metricVariance_euclideanFlow_kernel_self, edist_self] at hv
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hv
  have hpos : (0 : ℝ) < t - s := sub_pos.2 hst
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hv
  exact le_of_mul_le_mul_right hv hpos

end Flow

end Bamler
