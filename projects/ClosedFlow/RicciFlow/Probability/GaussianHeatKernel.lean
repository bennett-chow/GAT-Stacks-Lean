/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import RicciFlow.MeasureTheory.MetricVariance

/-!
# Euclidean Gaussian heat kernels

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Example 3.48
(arXiv 2008.09298v2, `Ex_Rn_Gaussian`).

For the heat equation `∂ₜu = Δu` on a finite-dimensional real inner product space `E`, the heat
kernel of elapsed time `τ > 0` is the Gaussian `N(x, 2τ I)` with density
`(4πτ)^{-n/2} exp(-|x - y|²/(4τ))`. Here it is the law of `x + √(2τ) Z` for a standard Gaussian
`Z ∼ stdGaussian E`, which is the point mass at `x` when `τ = 0`.

Main results:
* `gaussianReal_prod_map_planeRotation`: `γ ⊗ γ` is invariant under plane rotations, for a
  centered real Gaussian `γ`.
* `gaussianReal_prod_map_add`, `stdGaussian_prod_map_add`: for independent copies,
  `a X + b Y` has the law of `√(a² + b²) X`.
* `stdGaussian_eq_map_prod_unit`: the standard Gaussian splits along a unit vector `e` into an
  independent orthogonal part and a real standard Gaussian multiple of `e`.
* `gaussianHeatKernel`: the heat kernels as Markov kernels. They are the identity at `τ = 0`
  (`gaussianHeatKernel_zero`) and satisfy Chapman–Kolmogorov (`gaussianHeatKernel_comp`).
* `metricVariance_gaussianHeatMeasure`: `Var(ν_x, ν_y) = |x - y|² + 4 (dim E) τ`, the
  computation in Example 3.48.
* Normalization check against the source formula: on `EuclideanSpace ℝ ι` the heat measure has
  independent coordinates `N(xᵢ, 2τ)` (`gaussianHeatMeasure_eq_map_pi`), whose density is
  `(4πτ)^{-1/2} exp(-(y - xᵢ)²/(4τ))` (`gaussianPDFReal_two_mul`).
-/

open MeasureTheory Complex TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace ProbabilityTheory

/-- On the real line the dual characteristic function is the characteristic function at the
value of the functional at `1`. -/
theorem charFunDual_real (μ : Measure ℝ) (L : StrongDual ℝ ℝ) :
    charFunDual μ L = charFun μ (L 1) := by
  rw [charFunDual_apply, charFun_apply_real]
  congr with x
  have : L x = L 1 * x := by
    rw [mul_comm, ← smul_eq_mul, ← L.map_smul, smul_eq_mul, mul_one]
  rw [this]
  push_cast
  ring

/-- The rotation of the plane with cosine `c` and sine `s`. -/
def planeRotation (c s : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (c • ContinuousLinearMap.fst ℝ ℝ ℝ - s • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (s • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The plane rotation in coordinates. -/
@[simp] theorem planeRotation_apply (c s : ℝ) (p : ℝ × ℝ) :
    planeRotation c s p = (c * p.1 - s * p.2, s * p.1 + c * p.2) := by
  simp [planeRotation]

/-- The product of two centered real Gaussians of equal variance is invariant under plane
rotations. -/
theorem gaussianReal_prod_map_planeRotation (v : ℝ≥0) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).map (planeRotation c s) =
      (gaussianReal 0 v).prod (gaussianReal 0 v) := by
  apply Measure.ext_of_charFunDual
  ext L
  have hL (a b : ℝ) : L (a, b) = a * L (1, 0) + b * L (0, 1) := by
    have : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod, charFunDual_real, charFunDual_real,
    charFunDual_real, charFunDual_real]
  simp only [charFun_gaussianReal, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, planeRotation_apply]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [mul_one, mul_zero, sub_zero, add_zero, zero_sub, zero_add]
  rw [hL c s, hL (-s) c]
  have h' : ((c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1) := by exact_mod_cast h
  push_cast
  linear_combination (-(v : ℂ) * ((L (1, 0) : ℂ) ^ 2 + (L (0, 1) : ℂ) ^ 2) / 2) * h'


/-- The characteristic function of the law of `f X + g Y` for independent `X ∼ μ`, `Y ∼ ν`. -/
theorem charFun_map_prod_add {E α β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace α]
    [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] {f : α → E} {g : β → E}
    (hf : Measurable f) (hg : Measurable g) (t : E) :
    charFun ((μ.prod ν).map (fun p => f p.1 + g p.2)) t =
      charFun (μ.map f) t * charFun (ν.map g) t := by
  rw [charFun_apply, charFun_apply, charFun_apply,
    integral_map (show Measurable fun p : α × β => f p.1 + g p.2 from
      (hf.comp measurable_fst).add (hg.comp measurable_snd)).aemeasurable (by fun_prop),
    integral_map hf.aemeasurable (by fun_prop), integral_map hg.aemeasurable (by fun_prop),
    ← integral_prod_mul]
  congr with p
  rw [inner_add_left, ofReal_add, add_mul, Complex.exp_add]

/-- Independent centered real Gaussians: `a X + b Y` has the law of `√(a² + b²) X`. -/
theorem gaussianReal_prod_map_add (v : ℝ≥0) (a b : ℝ) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).map (fun p => a * p.1 + b * p.2) =
      (gaussianReal 0 v).map (fun u => Real.sqrt (a ^ 2 + b ^ 2) * u) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_prod_add _ _ (measurable_const_mul a) (measurable_const_mul b),
    charFun_map_mul, charFun_map_mul, charFun_map_mul]
  simp only [charFun_gaussianReal, ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [← Complex.exp_add]
  congr 1
  have h : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have h' : ((Real.sqrt (a ^ 2 + b ^ 2) : ℝ) : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    exact_mod_cast h
  push_cast
  linear_combination (-(v : ℂ) * (t : ℂ) ^ 2 / 2) * h'.symm

section stdGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Independent standard Gaussians: `a X + b Y` has the law of `√(a² + b²) X`. -/
theorem stdGaussian_prod_map_add (a b : ℝ) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p => a • p.1 + b • p.2) =
      (stdGaussian E).map (fun z => Real.sqrt (a ^ 2 + b ^ 2) • z) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_prod_add _ _ (measurable_const_smul a) (measurable_const_smul b),
    charFun_map_smul, charFun_map_smul, charFun_map_smul]
  simp only [charFun_stdGaussian]
  rw [← Complex.exp_add]
  congr 1
  have h : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hr : ‖a • t‖ ^ 2 + ‖b • t‖ ^ 2 = ‖Real.sqrt (a ^ 2 + b ^ 2) • t‖ ^ 2 := by
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h]
    ring
  have hr' : (‖a • t‖ : ℂ) ^ 2 + (‖b • t‖ : ℂ) ^ 2 =
      (‖Real.sqrt (a ^ 2 + b ^ 2) • t‖ : ℂ) ^ 2 := by exact_mod_cast hr
  linear_combination (-1 / 2 : ℂ) * hr'

/-- Decomposition of the standard Gaussian along a unit vector `e`: an independent standard
Gaussian orthogonal part and a standard real Gaussian multiple of `e`. -/
theorem stdGaussian_eq_map_prod_unit {e : E} (he : ‖e‖ = 1) :
    ((stdGaussian E).prod (gaussianReal 0 1)).map (fun p => (p.1 - ⟪e, p.1⟫ • e) + p.2 • e) =
      stdGaussian E := by
  apply Measure.ext_of_charFun
  ext t
  have hm1 : Measurable fun w : E => w - ⟪e, w⟫ • e := by fun_prop
  have hm2 : Measurable fun r : ℝ => r • e := by fun_prop
  rw [charFun_map_prod_add _ _ hm1 hm2]
  have h1 : charFun ((stdGaussian E).map fun w => w - ⟪e, w⟫ • e) t =
      charFun (stdGaussian E) (t - ⟪e, t⟫ • e) := by
    rw [charFun_apply, charFun_apply, integral_map hm1.aemeasurable (by fun_prop)]
    congr with w
    congr 3
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm e w, real_inner_comm t w]
    ring
  have h2 : charFun ((gaussianReal 0 1).map fun r : ℝ => r • e) t =
      charFun (gaussianReal 0 1) ⟪e, t⟫ := by
    rw [charFun_apply, charFun_apply_real, integral_map hm2.aemeasurable (by fun_prop)]
    congr with r
    rw [real_inner_smul_left]
    push_cast
    ring_nf
  rw [h1, h2, charFun_stdGaussian, charFun_stdGaussian, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  have hn : ‖t - ⟪e, t⟫ • e‖ ^ 2 = ‖t‖ ^ 2 - ⟪e, t⟫ ^ 2 := by
    rw [@norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, he, Real.norm_eq_abs,
      sq_abs, real_inner_comm]
    ring
  have hn' : (‖t - ⟪e, t⟫ • e‖ : ℂ) ^ 2 = (‖t‖ : ℂ) ^ 2 - (⟪e, t⟫ : ℂ) ^ 2 := by
    exact_mod_cast hn
  push_cast
  linear_combination (-1 / 2 : ℂ) * hn'

/-- The second moment of the standard Gaussian is the dimension. -/
theorem integral_norm_sq_stdGaussian :
    ∫ z, ‖z‖ ^ 2 ∂(stdGaussian E) = Module.finrank ℝ E := by
  set b := stdOrthonormalBasis ℝ E
  have hsum (z : E) : ‖z‖ ^ 2 = ∑ i, (innerSL ℝ (b i) z) ^ 2 := by
    rw [← b.sum_sq_inner_right z]
    simp
  simp_rw [hsum]
  rw [integral_finsetSum]
  · have hi (i : Fin (Module.finrank ℝ E)) :
        ∫ z, (innerSL ℝ (b i) z) ^ 2 ∂stdGaussian E = 1 := by
      rw [← variance_of_integral_eq_zero (by fun_prop) (integral_strongDual_stdGaussian _),
        variance_dual_stdGaussian, innerSL_apply_norm, b.orthonormal.1 i]
      simp
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · intro i _
    exact (IsGaussian.memLp_dual _ _ 2 (by simp)).integrable_sq

/-- The squared norm is integrable for the standard Gaussian. -/
theorem integrable_norm_sq_stdGaussian :
    Integrable (fun z : E => ‖z‖ ^ 2) (stdGaussian E) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable_norm_pow two_ne_zero

/-- The squared norm of a translated dilated standard Gaussian is integrable. -/
theorem integrable_norm_add_smul_sq_stdGaussian (v : E) (c : ℝ) :
    Integrable (fun z : E => ‖v + c • z‖ ^ 2) (stdGaussian E) :=
  ((memLp_const v).add ((IsGaussian.memLp_two_id (μ := stdGaussian E)).const_smul c)
    ).integrable_norm_pow two_ne_zero

/-- Second moment of a translated and dilated standard Gaussian about the origin. -/
theorem integral_norm_add_smul_sq_stdGaussian (v : E) (c : ℝ) :
    ∫ z, ‖v + c • z‖ ^ 2 ∂(stdGaussian E) = ‖v‖ ^ 2 + c ^ 2 * Module.finrank ℝ E := by
  have hexp (z : E) : ‖v + c • z‖ ^ 2 = ‖v‖ ^ 2 + 2 * c * innerSL ℝ v z + c ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      innerSL_apply_apply]
    ring
  simp_rw [hexp]
  have h1 : Integrable (fun z : E => 2 * c * innerSL ℝ v z) (stdGaussian E) :=
    (IsGaussian.integrable_dual _ _).const_mul _
  have h2 : Integrable (fun z : E => c ^ 2 * ‖z‖ ^ 2) (stdGaussian E) :=
    integrable_norm_sq_stdGaussian.const_mul _
  have h0 : Integrable (fun z : E => ‖v‖ ^ 2 + 2 * c * innerSL ℝ v z) (stdGaussian E) :=
    (integrable_const _).add h1
  rw [integral_add h0 h2, integral_add (integrable_const _) h1,
    integral_const_mul, integral_const_mul, integral_strongDual_stdGaussian,
    integral_norm_sq_stdGaussian]
  simp

end stdGaussian

section HeatKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Euclidean heat measure `N(x, 2τ I)` for the heat equation `∂ₜu = Δu`: the law of
`x + √(2τ) Z` for a standard Gaussian `Z`. At `τ = 0` it is the point mass at `x`. -/
def gaussianHeatMeasure (τ : ℝ≥0) (x : E) : Measure E :=
  (stdGaussian E).map (fun z => x + Real.sqrt (2 * τ) • z)

/-- Heat measures are probability measures. -/
instance (τ : ℝ≥0) (x : E) : IsProbabilityMeasure (gaussianHeatMeasure τ x) := by
  unfold gaussianHeatMeasure
  infer_instance

/-- The heat measure of a measurable set. -/
theorem gaussianHeatMeasure_apply (τ : ℝ≥0) (x : E) {s : Set E} (hs : MeasurableSet s) :
    gaussianHeatMeasure τ x s = stdGaussian E {z | x + Real.sqrt (2 * τ) • z ∈ s} :=
  Measure.map_apply (by fun_prop) hs

/-- Integrals against the heat measure are Gaussian integrals of translates. -/
theorem integral_gaussianHeatMeasure (τ : ℝ≥0) (x : E) {g : E → ℝ}
    (hg : AEStronglyMeasurable g (gaussianHeatMeasure τ x)) :
    ∫ y, g y ∂gaussianHeatMeasure τ x = ∫ z, g (x + Real.sqrt (2 * τ) • z) ∂stdGaussian E :=
  integral_map (by fun_prop) hg

/-- The heat measure depends measurably on its center. -/
theorem measurable_gaussianHeatMeasure (τ : ℝ≥0) :
    Measurable (gaussianHeatMeasure (E := E) τ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hS : MeasurableSet {p : E × E | p.1 + Real.sqrt (2 * τ) • p.2 ∈ s} :=
    (by fun_prop : Measurable fun p : E × E => p.1 + Real.sqrt (2 * τ) • p.2) hs
  simp_rw [gaussianHeatMeasure_apply τ _ hs]
  exact measurable_measure_prodMk_left hS

/-- The Euclidean heat kernel of elapsed time `τ`, as a Markov kernel from the later slice to the
earlier slice. -/
def gaussianHeatKernel (τ : ℝ≥0) : Kernel E E :=
  ⟨gaussianHeatMeasure τ, measurable_gaussianHeatMeasure τ⟩

/-- The rows of the heat kernel are the heat measures. -/
@[simp] theorem gaussianHeatKernel_apply (τ : ℝ≥0) (x : E) :
    gaussianHeatKernel τ x = gaussianHeatMeasure τ x := rfl

/-- The heat kernels are Markov kernels. -/
instance (τ : ℝ≥0) : IsMarkovKernel (gaussianHeatKernel (E := E) τ) :=
  ⟨fun x => by rw [gaussianHeatKernel_apply]; infer_instance⟩

/-- At zero elapsed time the heat kernel is the identity kernel. -/
theorem gaussianHeatKernel_zero : gaussianHeatKernel (E := E) 0 = Kernel.id := by
  ext1 x
  simp [gaussianHeatMeasure, Measure.map_const, Kernel.id_apply]

/-- Chapman–Kolmogorov for the Euclidean heat kernels. -/
theorem gaussianHeatKernel_comp (τ₁ τ₂ : ℝ≥0) :
    gaussianHeatKernel τ₁ ∘ₖ gaussianHeatKernel τ₂ = gaussianHeatKernel (E := E) (τ₁ + τ₂) := by
  ext x s hs
  set c₁ := Real.sqrt (2 * τ₁)
  set c₂ := Real.sqrt (2 * τ₂)
  rw [Kernel.comp_apply' _ _ _ hs, gaussianHeatKernel_apply, gaussianHeatMeasure,
    lintegral_map (Kernel.measurable_coe _ hs) (by fun_prop)]
  simp only [gaussianHeatKernel_apply, gaussianHeatMeasure_apply _ _ hs]
  have hS : MeasurableSet {p : E × E | x + (c₂ • p.1 + c₁ • p.2) ∈ s} :=
    (by fun_prop : Measurable fun p : E × E => x + (c₂ • p.1 + c₁ • p.2)) hs
  have hT : MeasurableSet {w : E | x + w ∈ s} := (by fun_prop : Measurable (x + ·)) hs
  have key : ∫⁻ z₂, stdGaussian E {z | x + c₂ • z₂ + c₁ • z ∈ s} ∂stdGaussian E =
      ((stdGaussian E).prod (stdGaussian E)) {p : E × E | x + (c₂ • p.1 + c₁ • p.2) ∈ s} := by
    rw [Measure.prod_apply hS]
    simp_rw [add_assoc]
    rfl
  rw [key, ← Set.preimage_ofPred_eq (p := fun w => x + w ∈ s)
      (f := fun p : E × E => c₂ • p.1 + c₁ • p.2),
    ← Measure.map_apply (by fun_prop) hT, stdGaussian_prod_map_add,
    Measure.map_apply (by fun_prop) hT]
  have hc : Real.sqrt (c₂ ^ 2 + c₁ ^ 2) = Real.sqrt (2 * ((τ₁ + τ₂ : ℝ≥0) : ℝ)) := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast
    ring_nf
  rw [hc]
  rfl

/-- The squared distance from a point, integrated against a heat measure. -/
theorem lintegral_edist_sq_gaussianHeatMeasure (τ : ℝ≥0) (a y : E) :
    ∫⁻ b, edist a b ^ 2 ∂gaussianHeatMeasure τ y =
      ENNReal.ofReal (‖a - y‖ ^ 2 + 2 * τ * Module.finrank ℝ E) := by
  rw [gaussianHeatMeasure, lintegral_map (by fun_prop) (by fun_prop)]
  have hpt (z : E) : edist a (y + Real.sqrt (2 * τ) • z) ^ 2 =
      ENNReal.ofReal (‖(a - y) + (-Real.sqrt (2 * τ)) • z‖ ^ 2) := by
    rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    congr 3
    rw [neg_smul]
    abel
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_add_smul_sq_stdGaussian _ _)
    (ae_of_all _ fun _ => by positivity), integral_norm_add_smul_sq_stdGaussian, neg_sq,
    Real.sq_sqrt (by positivity)]

/-- **Variance of Euclidean heat kernels.** `Var(ν_{x;s}, ν_{y;s}) = |x - y|² + 4n(t - s)`. -/
theorem metricVariance_gaussianHeatMeasure (τ : ℝ≥0) (x y : E) :
    metricVariance (gaussianHeatMeasure τ x) (gaussianHeatMeasure τ y) =
      edist x y ^ 2 + ENNReal.ofReal (4 * Module.finrank ℝ E * τ) := by
  unfold metricVariance
  simp_rw [lintegral_edist_sq_gaussianHeatMeasure]
  rw [gaussianHeatMeasure, lintegral_map (by fun_prop) (by fun_prop)]
  have hpt (z : E) : ‖x + Real.sqrt (2 * τ) • z - y‖ ^ 2 + 2 * τ * Module.finrank ℝ E =
      ‖(x - y) + Real.sqrt (2 * τ) • z‖ ^ 2 + 2 * τ * Module.finrank ℝ E := by
    congr 3
    abel
  simp_rw [hpt]
  have hint : Integrable (fun z : E => ‖(x - y) + Real.sqrt (2 * τ) • z‖ ^ 2 +
      2 * τ * Module.finrank ℝ E) (stdGaussian E) :=
    (integrable_norm_add_smul_sq_stdGaussian _ _).add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity),
    integral_add (integrable_norm_add_smul_sq_stdGaussian _ _) (integrable_const _),
    integral_norm_add_smul_sq_stdGaussian, integral_const, Real.sq_sqrt (by positivity),
    edist_dist, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [probReal_univ, one_smul]
  ring

end HeatKernel

section Coordinates

variable {ι : Type*} [Fintype ι]

/-- **Normalization check.** On `ℝⁿ = EuclideanSpace ℝ ι` the heat measure `ν_{x;τ}` has
independent coordinates with laws `N(xᵢ, 2τ)`. With `gaussianPDFReal_two_mul` this is the source
formula `(4πτ)^{-n/2} exp(-|x - y|²/(4τ)) dy` as a product of one-dimensional densities. -/
theorem gaussianHeatMeasure_eq_map_pi (τ : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    gaussianHeatMeasure τ x =
      (Measure.pi fun i => gaussianReal (x i) (2 * τ)).map (WithLp.toLp 2) := by
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ ι)
  ext t
  have hm : gaussianHeatMeasure τ x =
      ((stdGaussian (EuclideanSpace ℝ ι)).map fun z => Real.sqrt (2 * τ) • z).map (x + ·) := by
    rw [gaussianHeatMeasure, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hm, charFun_map_const_add, charFun_map_smul, charFun_stdGaussian, charFun_pi]
  simp_rw [charFun_gaussianReal, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have h1 : ‖Real.sqrt (2 * τ) • t‖ ^ 2 = 2 * τ * ∑ i, t i ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity),
      EuclideanSpace.real_norm_sq_eq]
  have h2 : ⟪x, t⟫ = ∑ i, t i * x i := by
    rw [PiLp.inner_apply]
    congr 1 with i
  have h1' : ((‖Real.sqrt (2 * τ) • t‖ : ℝ) : ℂ) ^ 2 =
      2 * (τ : ℂ) * ∑ i, ((t i : ℝ) : ℂ) ^ 2 := by exact_mod_cast h1
  have h2' : ((⟪x, t⟫ : ℝ) : ℂ) = ∑ i, ((t i : ℝ) : ℂ) * ((x i : ℝ) : ℂ) := by
    exact_mod_cast h2
  rw [h1', h2']
  push_cast
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
  ring_nf

/-- The one-dimensional density of `N(m, 2τ)` is `(4πτ)^{-1/2} exp(-(y - m)²/(4τ))`, the factor
in Example 3.48. -/
theorem gaussianPDFReal_two_mul (m : ℝ) (τ : ℝ≥0) (y : ℝ) :
    gaussianPDFReal m (2 * τ) y =
      (Real.sqrt (4 * Real.pi * τ))⁻¹ * Real.exp (-(y - m) ^ 2 / (4 * τ)) := by
  rw [gaussianPDFReal]
  push_cast
  congr 2 <;> ring_nf

end Coordinates

end ProbabilityTheory
