module

public import DGExt.Analysis.Measure.Wasserstein.Defs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The variance of probability measures on a metric space

This file formalizes Bamler's variance, *Entropy and heat kernel bounds on a Ricci flow
background*, arXiv:2008.07093v3, Definition 3.1 (and the same definition in *Compactness
theory of the space of Super Ricci flows*, arXiv:2008.09298v2, Definition 2.2):

`Var(μ₁, μ₂) = ∬ d(x₁,x₂)² dμ₁(x₁) dμ₂(x₂)`.

The integral is the Lebesgue integral in `ℝ≥0∞`, so infinite variance is allowed.  The
one-argument form `Var(μ)` is `variance μ μ`; it is exposed as `varianceSelf`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory ENNReal

namespace DifferentialGeometry

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Cauchy--Schwarz for the integral of a nonnegative function against a probability
measure: `(∫ k)² ≤ ∫ k²`.  This is Hölder's inequality with exponents `2,2` and the test
function `1`. -/
theorem lintegral_sq_le_lintegral_sq {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y}
    [hρ : IsProbabilityMeasure ρ] {k : Y → ℝ≥0∞} (hk : AEMeasurable k ρ) :
    (∫⁻ y, k y ∂ρ) ^ 2 ≤ ∫⁻ y, k y ^ 2 ∂ρ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ (p := 2) (q := 2)
    Real.HolderConjugate.two_two (f := fun y => k y) (g := fun _ => (1 : ℝ≥0∞))
    hk aemeasurable_const
  simp only [Pi.mul_apply, mul_one] at h
  have h2 : (∫⁻ y, k y ^ (2 : ℝ) ∂ρ) = ∫⁻ y, k y ^ 2 ∂ρ := by
    congr 1 with y
    exact ENNReal.rpow_natCast (k y) 2
  have h3 : (∫⁻ y, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂ρ) = 1 := by
    simp
  rw [h2, h3] at h
  have hle : (∫⁻ y, k y ∂ρ) ≤ (∫⁻ y, k y ^ 2 ∂ρ) ^ ((1 : ℝ) / 2) := by
    simpa only [mul_one, one_rpow] using h
  calc
    (∫⁻ y, k y ∂ρ) ^ 2 = (∫⁻ y, k y ∂ρ) ^ (2 : ℝ) :=
      (ENNReal.rpow_natCast _ 2).symm
    _ ≤ ((∫⁻ y, k y ^ 2 ∂ρ) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow hle (by norm_num)
    _ = ∫⁻ y, k y ^ 2 ∂ρ := by
      rw [← ENNReal.rpow_mul]
      norm_num

/-- The squared-distance kernel `(x,y) ↦ d(x,y)²`, as an `ℝ≥0∞`-valued function on the
product. -/
noncomputable def distSqKernel (x y : X) : ℝ≥0∞ :=
  ENNReal.ofReal (dist x y ^ 2)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
@[simp]
theorem distSqKernel_comm (x y : X) : distSqKernel x y = distSqKernel y x := by
  simp only [distSqKernel, dist_comm]

theorem measurable_distSqKernel : Measurable (fun z : X × X => distSqKernel z.1 z.2) := by
  unfold distSqKernel
  have h : Continuous (fun z : X × X => dist z.1 z.2 ^ 2) := by fun_prop
  exact ENNReal.continuous_ofReal.measurable.comp h.measurable

theorem measurable_distSqKernel_left (x : X) :
    Measurable (fun y => distSqKernel x y) :=
  measurable_distSqKernel.comp (measurable_const.prodMk measurable_id)

theorem measurable_distSqKernel_right (y : X) :
    Measurable (fun x => distSqKernel x y) :=
  measurable_distSqKernel.comp (measurable_id.prodMk measurable_const)

/-- Bamler's variance between two probability measures
(arXiv:2008.07093v3, Definition 3.1; arXiv:2008.09298v2, Definition 2.2):
`Var(μ₁, μ₂) = ∬ d(x₁,x₂)² dμ₁(x₁) dμ₂(x₂)`. -/
noncomputable def variance (μ ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, distSqKernel x y ∂(ν : Measure X) ∂(μ : Measure X)

/-- The one-argument variance `Var(μ) = Var(μ, μ)` of Bamler's Definition 3.1. -/
noncomputable def varianceSelf (μ : ProbabilityMeasure X) : ℝ≥0∞ :=
  variance μ μ

/-- The variance is symmetric in its two arguments (Tonelli's theorem and symmetry of the
distance). -/
theorem variance_comm (μ ν : ProbabilityMeasure X) : variance μ ν = variance ν μ := by
  unfold variance
  rw [lintegral_lintegral_swap (f := fun x y => distSqKernel x y)
    measurable_distSqKernel.aemeasurable]
  simp_rw [distSqKernel_comm]

omit [BorelSpace X] [SecondCountableTopology X] in
@[simp]
theorem varianceSelf_eq (μ : ProbabilityMeasure X) : varianceSelf μ = variance μ μ := rfl

/-- Variance against a Dirac measure: `Var(δ_x, μ) = ∫ d(x,y)² dμ(y)`. -/
theorem variance_dirac_left (x : X) (ν : ProbabilityMeasure X) :
    variance (diracProba x) ν = ∫⁻ y, distSqKernel x y ∂(ν : Measure X) := by
  unfold variance
  simp only [diracProba, ProbabilityMeasure.coe_mk]
  simpa only using
    (lintegral_dirac' x (f := fun x' => ∫⁻ y, distSqKernel x' y ∂(ν : Measure X))
      measurable_distSqKernel.lintegral_prod_right)

/-- Variance between two Dirac measures is the squared distance of their base points:
`Var(δ_x, δ_y) = d(x,y)²`. -/
theorem variance_dirac (x y : X) :
    variance (diracProba x) (diracProba y) = distSqKernel x y := by
  rw [variance_dirac_left]
  simp only [diracProba, ProbabilityMeasure.coe_mk]
  simpa only using
    (lintegral_dirac' y (f := fun y' => distSqKernel x y') (measurable_distSqKernel_left x))

/-- In particular `Var(δ_x) = 0`. -/
@[simp]
theorem variance_dirac_self (x : X) :
    variance (diracProba x) (diracProba x) = 0 := by
  rw [variance_dirac]
  simp [distSqKernel]

/-- `Var(δ_x, μ) = 0` only in the degenerate case where `μ` is supported at `x`; this
special case is recorded as a check of the definition. -/
@[simp]
theorem varianceSelf_dirac (x : X) : varianceSelf (diracProba x) = 0 := by
  simp [varianceSelf]

/-- The `W_1`-distance is bounded by the first moment `∬ d(x,y) dμ(x)dν(y)`.  This is
the first half of Bamler's inequality `d_{W_1} ≤ sqrt(Var)`
(arXiv:2008.07093v3, Lemma 3.2): the Lipschitz dual formula is bounded by the
Kantorovich--Rubinstein transport cost, which is at most the first moment. -/
theorem wassersteinOne_le_firstMoment (μ ν : ProbabilityMeasure X) :
    wassersteinOne μ ν ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (dist x y) ∂(ν : Measure X) ∂(μ : Measure X) := by
  rw [wassersteinOne_eq_iSup_abs]
  refine iSup_le fun f => ?_
  have hf_int_μ : Integrable f (μ : Measure X) := f.integrable _
  have hf_int_ν : Integrable f (ν : Measure X) := f.integrable _
  have hf_fst : Integrable (fun z : X × X => f z.1)
      ((μ : Measure X).prod (ν : Measure X)) := hf_int_μ.comp_fst (ν : Measure X)
  have hf_snd : Integrable (fun z : X × X => f z.2)
      ((μ : Measure X).prod (ν : Measure X)) := hf_int_ν.comp_snd (μ : Measure X)
  have hsub_int : Integrable (fun z : X × X => f z.1 - f z.2)
      ((μ : Measure X).prod (ν : Measure X)) := hf_fst.sub hf_snd
  have hD : lipschitzIntegralDiff μ ν f =
      ∫ z : X × X, (f z.1 - f z.2) ∂((μ : Measure X).prod (ν : Measure X)) := by
    have h1 : lipschitzIntegralDiff μ ν f =
        ∫ z, f z.1 ∂((μ : Measure X).prod (ν : Measure X)) -
          ∫ z, f z.2 ∂((μ : Measure X).prod (ν : Measure X)) := by
      rw [lipschitzIntegralDiff, integral_fun_fst, integral_fun_snd]
      simp [Measure.real_def]
    have h2 : (∫ z, f z.1 ∂((μ : Measure X).prod (ν : Measure X)) -
          ∫ z, f z.2 ∂((μ : Measure X).prod (ν : Measure X))) =
        ∫ z, (f z.1 - f z.2) ∂((μ : Measure X).prod (ν : Measure X)) :=
      (integral_sub hf_fst hf_snd).symm
    exact h1.trans h2
  rw [hD]
  have hmeas : Measurable (fun z : X × X => ENNReal.ofReal (dist z.1 z.2)) :=
    ENNReal.measurable_ofReal.comp measurable_dist
  calc
    ENNReal.ofReal |∫ z, (f z.1 - f z.2) ∂((μ : Measure X).prod (ν : Measure X))| =
        ‖∫ z, (f z.1 - f z.2) ∂((μ : Measure X).prod (ν : Measure X))‖ₑ := by
      rw [Real.enorm_eq_ofReal_abs]
    _ ≤ ∫⁻ z, ‖f z.1 - f z.2‖ₑ ∂((μ : Measure X).prod (ν : Measure X)) :=
      enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z, ENNReal.ofReal (dist z.1 z.2) ∂((μ : Measure X).prod (ν : Measure X)) := by
      refine lintegral_mono fun z => ?_
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
          f.lipschitz.dist_le_mul z.1 z.2)
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (dist x y) ∂(ν : Measure X) ∂(μ : Measure X) :=
      lintegral_prod _ hmeas.aemeasurable

/-- Bamler's inequality `d_{W_1}(μ₁,μ₂)² ≤ Var(μ₁,μ₂)`
(arXiv:2008.07093v3, Lemma 3.2, equation `(eq_Var_W1_relation)`), in squared form.  It is
obtained by combining `wassersteinOne_le_firstMoment` with Cauchy--Schwarz on the product
measure. -/
theorem wassersteinOne_sq_le_variance (μ ν : ProbabilityMeasure X) :
    wassersteinOne μ ν ^ 2 ≤ variance μ ν := by
  have hmeas : Measurable (fun z : X × X => ENNReal.ofReal (dist z.1 z.2)) :=
    ENNReal.measurable_ofReal.comp measurable_dist
  have hfirst := wassersteinOne_le_firstMoment μ ν
  have hM : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (dist x y) ∂(ν : Measure X) ∂(μ : Measure X)) =
      ∫⁻ z, ENNReal.ofReal (dist z.1 z.2) ∂((μ : Measure X).prod (ν : Measure X)) :=
    (lintegral_prod _ hmeas.aemeasurable).symm
  rw [hM] at hfirst
  have hcs := lintegral_sq_le_lintegral_sq
    (ρ := (μ : Measure X).prod (ν : Measure X)) hmeas.aemeasurable
  have hsq : (∫⁻ z, (ENNReal.ofReal (dist z.1 z.2)) ^ 2
      ∂((μ : Measure X).prod (ν : Measure X))) = variance μ ν := by
    rw [variance]
    rw [← lintegral_prod (fun z : X × X => distSqKernel z.1 z.2)
      measurable_distSqKernel.aemeasurable]
    congr 1 with z
    exact (ENNReal.ofReal_pow dist_nonneg 2).symm
  calc
    wassersteinOne μ ν ^ 2 ≤
        (∫⁻ z, ENNReal.ofReal (dist z.1 z.2)
          ∂((μ : Measure X).prod (ν : Measure X))) ^ 2 :=
      ENNReal.pow_le_pow_left hfirst
    _ ≤ ∫⁻ z, (ENNReal.ofReal (dist z.1 z.2)) ^ 2
        ∂((μ : Measure X).prod (ν : Measure X)) := hcs
    _ = variance μ ν := hsq

end DifferentialGeometry
