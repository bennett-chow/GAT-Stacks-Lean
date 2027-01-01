module

public import GenericTypeI.Section08.CubicTaylor
public import GenericTypeI.Section08.DichotomyCore
public import DGExt.Geometry.Curvature.WarpedProduct.CylinderScalar
public import DifferentialGeometry.Geometry.Metric.WarpedProduct.Hessian


/-!
# Section 8: cubic Taylor full close

This is the packet-named cubic-Taylor module and the single source of truth for
the headline reduction.  It imports `GenericTypeI.Section08.DichotomyCore` for
the ODE/Riccati/bootstrap core and the four metric/slice lemmas, and ports the
`x-h5` quotient-normalized `lem:cubic-taylor` work to the repaired `s16-wave15`
snapshot (`generic-type-i.tex`, lines 3673--3899).  It
computes the exact axial Gaussian mass/`W` formulas and their cubic Taylor data
with `O(a^4)` remainder, proves the unconditional general axial cutoff estimate,
and reduces the repaired headline `LemCubicTaylorStatement` to the single
general-cover cubic-Taylor input `Sec08GeneralCoverCubicTaylorInput`.  The
conditional bridge is `lem_cubic_taylor_of_coverTaylorInput`.  The packet-named
module is this file; `CubicTaylorClose` is a compatibility alias.

Sources:
* Manuscript (`paper/generic-type-i.tex`), Section 8, lines 3673--4645.
* Statements: `GenericTypeI/Statements/Section08.lean`.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Gaussian
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u

local instance sec08CloseCylMeasurable : MeasurableSpace Sec07CylModel :=
  DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
local instance sec08CloseCylBorel : BorelSpace Sec07CylModel := ⟨rfl⟩
local instance sec08CloseCylOpensMeasurable : OpensMeasurableSpace Sec07CylModel := by
  constructor
  rw [sec08CloseCylBorel.measurable_eq]

/-- The model potential `x²/4` is smooth. -/
lemma contMDiff_cylPotential_zero : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ (cylPotential 0) := by
  have h : cylPotential 0 = fun p : Sec07CylModel => p.2 ^ 2 / 4 := by
    funext p
    rw [cylPotential_apply]
    norm_num
  rw [h]
  exact (contMDiff_snd.pow 2).div_const 4

lemma sec08TensorJetNorm_zero (j : ℕ) (p : Sec07CylModel) :
    tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 2
      (fun _ => (0 : Tensor0SBundle.Tensor0SSpace 2 CylModelI _)) j p = 0 := by
  simp only [tensorSectionJetNormAt]
  apply Finset.sum_eq_zero
  intro m _
  have hconst : (fun v : EuclideanSpace ℝ (Fin 2) × ℝ =>
      Tensor0SBundle.Tensor0SSpace.toModel
        (0 : Tensor0SBundle.Tensor0SSpace 2 CylModelI
          ((extChartAt CylModelI p).symm v))) = fun _ => 0 := by
    funext v
    exact Tensor0SBundle.Tensor0SSpace.toModel_zero
  rw [hconst]
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [iteratedFDerivWithin_const_of_ne hm]
    simp

lemma sec08CovJetField_eq_zero_of_eq_zero
    (T : Tensor0SBundle.Tensor0SField (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 2) × ℝ) (H := CylSp) (I := CylModelI)
      (M := Sec07CylModel) (n := (∞ : WithTop ℕ∞)) 0) (hT : T = 0) (m : ℕ) :
    covJetField (I := CylModelI) cylMetric T m = 0 := by
  induction m with
  | zero => exact hT
  | succ k ih =>
      rw [covJetField]
      apply DFunLike.ext
      intro x
      rw [Tensor0SBundle.totalNabla0S_apply]
      rw [Tensor0SBundle.totalNabla0SFun_congr (s := 0 + k)
        (cov := DifferentialGeometry.Geometry.Curvature.metricCov cylMetric)
        (cov' := DifferentialGeometry.Geometry.Curvature.metricCov cylMetric) rfl ih x]
      simpa using Tensor0SBundle.totalNabla0SFun_smul (I := CylModelI)
        (M := Sec07CylModel) (DifferentialGeometry.Geometry.Curvature.metricCov cylMetric)
        (0 : ℝ) (0 : Tensor0SBundle.Tensor0SField (𝕜 := ℝ)
          (E := EuclideanSpace ℝ (Fin 2) × ℝ) (H := CylSp) (I := CylModelI)
          (M := Sec07CylModel) (n := (∞ : WithTop ℕ∞)) (0 + k)) x

lemma sec08FromScalarField_eq_zero
    (q : Sec07CylModel → ℝ) (hq : ∀ x, q x = 0)
    (hq' : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ q) :
    Tensor0SBundle.Tensor0SField.fromScalarField (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 2) × ℝ) (H := CylSp) (I := CylModelI)
      (M := Sec07CylModel) (n := (∞ : WithTop ℕ∞)) q hq' = 0 := by
  ext x : 1
  ext v : 1
  change (ContinuousMultilinearMap.constOfIsEmpty ℝ
    (fun _ : Fin 0 => TangentSpace CylModelI x) (q x)) v = 0
  rw [hq x, ContinuousMultilinearMap.constOfIsEmpty_apply]

lemma sec08ScalarCovJetNorm_eq_zero
    (q : Sec07CylModel → ℝ) (hq : ∀ x, q x = 0)
    (hq' : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ q) (k : ℕ) (p : Sec07CylModel) :
    scalarCovJetNorm (I := CylModelI) (N := Sec07CylModel) cylMetric q hq' k p = 0 := by
  unfold scalarCovJetNorm covTensorJetNorm
  rw [sec08CovJetField_eq_zero_of_eq_zero
    (Tensor0SBundle.Tensor0SField.fromScalarField (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 2) × ℝ) (H := CylSp) (I := CylModelI)
      (M := Sec07CylModel) (n := (∞ : WithTop ℕ∞)) q hq')
    (sec08FromScalarField_eq_zero q hq hq') k]
  have hzero : Tensor0SBundle.normSq0S (I := CylModelI) cylMetric p (0 + k)
      (0 : Tensor0SBundle.Tensor0SSpace (0 + k) CylModelI p) = 0 :=
    (Tensor0SBundle.normSq0S_eq_zero_iff (I := CylModelI) cylMetric p (0 + k) 0).mpr rfl
  change Real.sqrt (Tensor0SBundle.normSq0S (I := CylModelI) cylMetric p (0 + k)
    (0 : Tensor0SBundle.Tensor0SSpace (0 + k) CylModelI p)) = 0
  rw [hzero]
  simp

lemma sec08ScalarJetNorm_eq_zero
    (q : Sec07CylModel → ℝ) (hq : ∀ x, q x = 0)
    (hq' : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ q) (j : ℕ) (p : Sec07CylModel) :
    scalarJetNormAt (I := CylModelI) (N := Sec07CylModel) cylMetric q hq' j p = 0 := by
  simp only [scalarJetNormAt, sec08ScalarCovJetNorm_eq_zero q hq hq']
  simp

lemma sec08ModelH2Scalar_zero (q : Sec07CylModel → ℝ) (hq : ∀ x, q x = 0)
    (hq' : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ q) : modelH2Scalar q hq' = 0 := by
  unfold modelH2Scalar
  have hjet : ∀ p : Sec07CylModel,
      scalarJetNormAt (I := CylModelI) (N := Sec07CylModel) cylMetric q hq' 2 p = 0 :=
    fun p => sec08ScalarJetNorm_eq_zero q hq hq' 2 p
  simp only [hjet]
  simp

lemma modelN_self_zero :
    modelN cylMetric (cylPotential 0) 0 0 contMDiff_cylPotential_zero = 0 := by
  have hzeta : (fun p : Sec07CylModel => modelZeta cylMetric 0 p) = fun _ => 0 := by
    funext p
    simp [modelZeta, modelMetricPerturbation]
  have hq : ∀ x : Sec07CylModel, modelQ (cylPotential 0) 0 0 x = 0 := by
    intro x
    simp [modelQ, modelPotentialError]
  unfold modelN
  change modelH2Tensor (fun p => modelZeta cylMetric 0 p) +
    modelH2Scalar (modelQ (cylPotential 0) 0 0) _ = 0
  rw [hzeta]
  have hscalar : modelH2Scalar (modelQ (cylPotential 0) 0 0)
      (by
        unfold modelQ
        exact (modelPotentialError_contMDiff (cylPotential 0) 0
          contMDiff_cylPotential_zero).sub (contMDiff_const.mul modelH_contMDiff)) = 0 :=
    sec08ModelH2Scalar_zero _ hq _
  rw [hscalar]
  have hten : modelH2Tensor (fun _ : Sec07CylModel =>
      (0 : Tensor0SBundle.Tensor0SSpace 2 CylModelI _)) = 0 := by
    unfold modelH2Tensor
    have hjet : ∀ p : Sec07CylModel,
        tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 2
          (fun _ => (0 : Tensor0SBundle.Tensor0SSpace 2 CylModelI _)) 2 p = 0 :=
      fun p => sec08TensorJetNorm_zero 2 p
    simp only [hjet]
    simp
  rw [hten]
  simp

/-! ## The antipodal model normalization -/

/-- The model combination `Θ - W + (Θ - 1)(V - 1)` of `LemCubicTaylorStatement` at
`a = 0` on the antipodal quotient model equals `-1`, not `0`. -/
theorem sec08_model_expression_antipodal :
    CylDeckGroup.antipodal.theta - modelW cylMetric (cylPotential 0) +
      (CylDeckGroup.antipodal.theta - 1) * (modelMass cylMetric (cylPotential 0) - 1) = -1 := by
  rw [sec08Antipodal_theta, modelW_cylPotential_zero, modelMass_cylPotential_zero]
  norm_num

lemma sec08ModelMetricPerturbation_self_zero :
    (fun p : Sec07CylModel => modelMetricPerturbation cylMetric p) = fun _ => 0 := by
  funext p
  unfold modelMetricPerturbation
  exact sub_self _

lemma sec08ModelPotentialError_self_zero :
    (fun p : Sec07CylModel => modelPotentialError (cylPotential 0) 0 p) = fun _ => 0 := by
  funext p
  simp [modelPotentialError]

lemma sec08ModelZeta_self_zero :
    (fun p : Sec07CylModel => modelZeta cylMetric 0 p) = fun _ => 0 := by
  funext p
  simp [modelZeta, modelMetricPerturbation]

lemma sec08ModelQ_self_zero :
    (fun p : Sec07CylModel => modelQ (cylPotential 0) 0 0 p) = fun _ => 0 := by
  funext p
  simp [modelQ, modelPotentialError]

/-! ## The quotient-normalized cubic Taylor statement -/

/-- The quotient-normalized total mass `V(G,F) = modelMass G F / |Γ|`.

`modelMass` integrates against the Riemannian volume of the product cover; a free deck
group of order `|Γ|` makes the quotient volume the cover volume divided by `|Γ|`
(manuscript lines 3673--3850: the integrals use the quotient and its probability when the
tangent has a deck group). -/
lemma sec08Antipodal_card : Nat.card CylDeckGroup.antipodal.Γ = 2 := by
  rcases CylDeckGroup.antipodal.kind_card with h | h
  · exact absurd h.1 (by simp [CylDeckGroup.antipodal])
  · exact h.2

/-- The quotient mass of the antipodal model is `1`. -/
theorem sec08Antipodal_modelMassQuot :
    modelMassQuot CylDeckGroup.antipodal cylMetric (cylPotential 0) = 1 := by
  unfold modelMassQuot
  rw [modelMass_cylPotential_zero, sec08Antipodal_card]
  norm_num

/-- The quotient `W` of the antipodal model is `-1`, which equals `Θ = c - 1`. -/
theorem sec08Antipodal_modelWQuot :
    modelWQuot CylDeckGroup.antipodal cylMetric (cylPotential 0) = -1 := by
  unfold modelWQuot
  rw [modelW_cylPotential_zero, sec08Antipodal_card]
  norm_num

/-- The quotient-normalized expression `Θ - W + (Θ-1)(V-1)` is `0` at the antipodal
model, in contrast with the unnormalized `-1` of `sec08_model_expression_antipodal`. -/
theorem sec08Fixed_model_expression_antipodal :
    CylDeckGroup.antipodal.theta - modelWQuot CylDeckGroup.antipodal cylMetric (cylPotential 0) +
      (CylDeckGroup.antipodal.theta - 1) *
        (modelMassQuot CylDeckGroup.antipodal cylMetric (cylPotential 0) - 1) = 0 := by
  rw [sec08Antipodal_theta, sec08Antipodal_modelWQuot, sec08Antipodal_modelMassQuot]
  norm_num

/-- Exact difference between the unnormalized and the quotient-normalized expressions:
the defect is exactly the mass and entropy of the `|Γ|`-fold cover, weighted by
`1 - 1/|Γ|`. -/
theorem sec08_model_expression_defect (Gq : CylDeckGroup.{u})
    (G : SmoothRiemannianMetric CylModelI Sec07CylModel) (F : Sec07CylModel → ℝ) :
    (Gq.theta - modelW G F + (Gq.theta - 1) * (modelMass G F - 1)) -
        (Gq.theta - modelWQuot Gq G F +
          (Gq.theta - 1) * (modelMassQuot Gq G F - 1)) =
      (1 - 1 / (Nat.card Gq.Γ : ℝ)) * ((Gq.theta - 1) * modelMass G F - modelW G F) := by
  unfold modelMassQuot modelWQuot
  have hcard : (Nat.card Gq.Γ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Gq.Γ)).ne'
  field_simp
  ring

/-- `lem:cubic-taylor` with the quotient normalization.  This is
`LemCubicTaylorStatement` with `modelW` and `modelMass` replaced by their quotient
normalizations `modelWQuot`, `modelMassQuot`; at the antipodal model its `a = 0` slice is
consistent, while the unnormalized statement is false. -/
def LemCubicTaylorStatementFixed : Prop :=
  ∃ (δ0 C : ℝ), 0 < δ0 ∧ 0 < C ∧
  ∀ (Gq : CylDeckGroup.{u}) (G : SmoothRiemannianMetric CylModelI Sec07CylModel)
    (F : Sec07CylModel → ℝ) (hF : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ F) (c R a : ℝ),
    1 ≤ R → c = Gq.c →
    CompactSupportMetricPerturbation G →
    CompactSupportPotentialPerturbation F c →
    (∃ Kset : Set Sec07CylModel, IsCompact Kset ∧
      (∀ p : Sec07CylModel, p ∉ Kset → modelMetricPerturbation G p = 0) ∧
      (∀ p : Sec07CylModel, p ∉ Kset → modelPotentialError F c p = 0) ∧
      Kset ⊆ {p : Sec07CylModel | |p.2| ≤ R}) →
    (∀ (γ : Gq.Γ) (p : Sec07CylModel) (v w : TangentSpace CylModelI p),
      modelMetricPerturbation G (γ • p)
        (fun i : Fin 2 => if i = 0
          then mfderiv CylModelI CylModelI (fun q : Sec07CylModel => γ • q) p v
          else mfderiv CylModelI CylModelI (fun q : Sec07CylModel => γ • q) p w) =
        modelMetricPerturbation G p (fun i : Fin 2 => if i = 0 then v else w)) →
    (∀ (γ : Gq.Γ) (p : Sec07CylModel), modelPotentialError F c (γ • p) =
      modelPotentialError F c p) →
    (∀ p : Sec07CylModel, |p.2| ≤ R →
      tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 2
        (fun p => modelMetricPerturbation G p) 2 p ≤ δ0 ∧
      scalarJetNormAt (I := CylModelI) (N := Sec07CylModel) cylMetric
        (modelPotentialError F c) (modelPotentialError_contMDiff F c hF) 2 p ≤ δ0) →
    (∀ p : Sec07CylModel, modelMetricPerturbation G p = a • modelK p + modelZeta G a p) →
    (∀ p : Sec07CylModel, modelPotentialError F c p = a * modelH p + modelQ F c a p) →
    (∫ p : Sec07CylModel,
      Tensor0SBundle.inner0S (I := CylModelI) (M := Sec07CylModel) cylMetric p 2
        (modelK p) (modelZeta G a p) ∂cylMeasure = 0) →
    |a| * R ^ 2 ≤ 1 →
    let N := modelN G F c a hF
    |Gq.theta - modelWQuot Gq G F + (Gq.theta - 1) * (modelMassQuot Gq G F - 1) -
        (32 / 3 : ℝ) * a ^ 3| ≤
      C * (1 + R) ^ C * (a ^ 4 + a ^ 2 * N + N ^ 2) ∧
    (∀ W : ℝ,
      |Gq.theta - W - (32 / 3 : ℝ) * a ^ 3| ≤
        C * (1 + R) ^ C * (a ^ 4 + a ^ 2 * N + N ^ 2) +
          C * |modelMassQuot Gq G F - 1| + |W - modelWQuot Gq G F|)


open DifferentialGeometry.Analysis.Gaussian in
lemma sec08IntegralExpNegSq {a : ℝ} (ha : -(1 / 4 : ℝ) < a) :
    (∫ x : ℝ, Real.exp (-a * x ^ 2) ∂rfGaussianMeasure) =
      (Real.sqrt (1 + 4 * a))⁻¹ := by
  rw [DifferentialGeometry.Analysis.Gaussian.integral_rfGaussian_eq_integral_density]
  have hpt : ∀ x : ℝ, Real.exp (-a * x ^ 2) * rfGaussianDensity x =
      (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(a + 1 / 4) * x ^ 2) := by
    intro x
    rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]
    rw [show -(a + 1 / 4) * x ^ 2 = -a * x ^ 2 + -(1 / 4 : ℝ) * x ^ 2 by ring]
    rw [Real.exp_add]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_gaussian]
  have hb : 0 < a + 1 / 4 := by linarith
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcoef : (4 * Real.pi) ^ (-(1 : ℝ) / 2) = (Real.sqrt (4 * Real.pi))⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring]
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * Real.pi) (1 / 2)]
    rw [← Real.sqrt_eq_rpow]
  have hsqrt4 : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
    rw [show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by ring]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2)]
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrtb : Real.sqrt (a + 1 / 4) * 2 = Real.sqrt (1 + 4 * a) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Real.sqrt_mul (le_of_lt hb)]
    congr 1
    ring
  rw [hcoef, hsqrt4]
  rw [Real.sqrt_div (le_of_lt hpi) (a + 1 / 4)]
  rw [← hsqrtb]
  have hbne : Real.sqrt (a + 1 / 4) ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hpne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  field_simp

lemma sec08IntegralCylExpNegH {a : ℝ} (ha : -(1 / 4 : ℝ) < a) :
    (∫ p : Sec07CylModel, Real.exp (-(a * sec08H p.2)) ∂cylMeasure) =
      Real.exp (2 * a) / Real.sqrt (1 + 4 * a) := by
  have hb : 0 < a + 1 / 4 := by linarith
  have hf0 : ∀ y : ℝ, 0 ≤ Real.exp (-(a * sec08H y)) := fun y => (Real.exp_pos _).le
  have hfm : Measurable (fun y : ℝ => Real.exp (-(a * sec08H y))) := by
    unfold sec08H
    fun_prop
  have hpt : (fun y : ℝ => Real.exp (-(a * sec08H y)) * rfGaussianDensity y) =
      fun y => Real.exp (2 * a) *
        ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(a + 1 / 4) * y ^ 2)) := by
    funext y
    rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]
    rw [show -(a * sec08H y) = 2 * a + -a * y ^ 2 by
      unfold sec08H
      ring]
    rw [Real.exp_add, show -(a + 1 / 4) * y ^ 2 = -a * y ^ 2 + -(1 / 4 : ℝ) * y ^ 2 by ring,
      Real.exp_add]
    ring
  have hf : Integrable (fun y : ℝ => Real.exp (-(a * sec08H y)) * rfGaussianDensity y)
      (volume : Measure ℝ) := by
    rw [hpt]
    have hbase : Integrable (fun y : ℝ => Real.exp (-(a + 1 / 4) * y ^ 2))
        (volume : Measure ℝ) := integrable_exp_neg_mul_sq hb
    exact (hbase.const_mul ((4 * Real.pi) ^ (-(1 : ℝ) / 2))).const_mul (Real.exp (2 * a))
  rw [integral_cylMeasure_axial_nonneg (fun y => Real.exp (-(a * sec08H y))) hfm hf0 hf]
  rw [DifferentialGeometry.Analysis.Gaussian.integral_rfGaussian_eq_integral_density]
  have hsplit : (∫ y : ℝ, Real.exp (-(a * sec08H y)) * rfGaussianDensity y) =
      ∫ y : ℝ, Real.exp (2 * a) *
        (Real.exp (-a * y ^ 2) * rfGaussianDensity y) := by
    apply integral_congr_ae
    filter_upwards with y
    rw [show -(a * sec08H y) = 2 * a + -a * y ^ 2 by
      unfold sec08H
      ring]
    rw [Real.exp_add]
    ring
  rw [hsplit, integral_const_mul]
  rw [← DifferentialGeometry.Analysis.Gaussian.integral_rfGaussian_eq_integral_density,
    sec08IntegralExpNegSq ha]
  ring



lemma sec08IntegrableExpNegH {a : ℝ} (ha : -(1 / 4 : ℝ) < a) :
    Integrable (fun p : Sec07CylModel => Real.exp (-(a * sec08H p.2))) cylMeasure := by
  have hb : 0 < a + 1 / 4 := by linarith
  have hf0 : ∀ y : ℝ, 0 ≤ Real.exp (-(a * sec08H y)) := fun y => (Real.exp_pos _).le
  have hfm : Measurable (fun y : ℝ => Real.exp (-(a * sec08H y))) := by
    unfold sec08H
    fun_prop
  have hpt : (fun y : ℝ => Real.exp (-(a * sec08H y)) * rfGaussianDensity y) =
      fun y => Real.exp (2 * a) *
        ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(a + 1 / 4) * y ^ 2)) := by
    funext y
    rw [rfGaussianDensity_eq]
    rw [show -(a * sec08H y) = 2 * a + -a * y ^ 2 by
      unfold sec08H
      ring]
    rw [Real.exp_add, show -(a + 1 / 4) * y ^ 2 = -a * y ^ 2 + -(1 / 4 : ℝ) * y ^ 2 by ring,
      Real.exp_add]
    ring
  have hf : Integrable (fun y : ℝ => Real.exp (-(a * sec08H y)) * rfGaussianDensity y)
      (volume : Measure ℝ) := by
    rw [hpt]
    have hbase : Integrable (fun y : ℝ => Real.exp (-(a + 1 / 4) * y ^ 2))
        (volume : Measure ℝ) := integrable_exp_neg_mul_sq hb
    exact (hbase.const_mul ((4 * Real.pi) ^ (-(1 : ℝ) / 2))).const_mul (Real.exp (2 * a))
  have hsqrtpos : 0 < Real.sqrt (1 + 4 * a) := Real.sqrt_pos.mpr (by linarith)
  have hc : 0 < Real.exp (2 * a) / Real.sqrt (1 + 4 * a) := by positivity
  exact integrable_cylMeasure_of_nonneg_integral (fun y => Real.exp (-(a * sec08H y)))
    hfm hf0 hf hc (sec08IntegralCylExpNegH ha)

/-- The axial Gaussian mass of the model path `e^{-aH}`, `H = x² - 2`. -/
noncomputable def modelPathMass (a : ℝ) : ℝ :=
  ∫ p : Sec07CylModel, Real.exp (-(a * sec08H p.2)) ∂cylMeasure

/-- The paper's exact model functional `J = ∫ e^{-q}(e^{-A} + A + q - ½(A')² + (q')²)dμ`
specialized to `A = aH`, `q = 0`, `H = x² - 2`, with `x` Gaussian of variance two. -/
noncomputable def modelPathJ (a : ℝ) : ℝ :=
  ∫ p : Sec07CylModel,
    (Real.exp (-(a * sec08H p.2)) + a * sec08H p.2 - 2 * a ^ 2 * p.2 ^ 2) ∂cylMeasure

lemma modelPathMass_eq {a : ℝ} (ha : -(1 / 4 : ℝ) < a) :
    modelPathMass a = Real.exp (2 * a) / Real.sqrt (1 + 4 * a) :=
  sec08IntegralCylExpNegH ha

lemma modelPathJ_eq {a : ℝ} (ha : -(1 / 4 : ℝ) < a) :
    modelPathJ a = Real.exp (2 * a) / Real.sqrt (1 + 4 * a) - 4 * a ^ 2 := by
  have hexp : Integrable (fun p : Sec07CylModel => Real.exp (-(a * sec08H p.2))) cylMeasure :=
    sec08IntegrableExpNegH ha
  have hx2 : Integrable (fun p : Sec07CylModel => sec08H p.2) cylMeasure := by
    have h1 : Integrable (fun p : Sec07CylModel => p.2 ^ 2) cylMeasure :=
      integrable_cylMeasure_x_sq
    have h2 : Integrable (fun p : Sec07CylModel => (2 : ℝ)) cylMeasure := integrable_const 2
    refine (h1.sub h2).congr ?_
    filter_upwards with p
    simp [sec08H]
  have haH : Integrable (fun p : Sec07CylModel => a * sec08H p.2) cylMeasure :=
    hx2.const_mul a
  have hax2 : Integrable (fun p : Sec07CylModel => 2 * a ^ 2 * p.2 ^ 2) cylMeasure :=
    (integrable_cylMeasure_x_sq).const_mul (2 * a ^ 2)
  unfold modelPathJ
  rw [show (∫ p : Sec07CylModel,
        Real.exp (-(a * sec08H p.2)) + a * sec08H p.2 - 2 * a ^ 2 * p.2 ^ 2
          ∂cylMeasure) =
      (∫ p : Sec07CylModel, Real.exp (-(a * sec08H p.2)) + a * sec08H p.2
          ∂cylMeasure) - ∫ p : Sec07CylModel, 2 * a ^ 2 * p.2 ^ 2 ∂cylMeasure from
    integral_sub (hexp.add haH) hax2]
  rw [integral_add hexp haH,
    ← modelPathMass, modelPathMass_eq ha]
  have hH : (∫ p : Sec07CylModel, a * sec08H p.2 ∂cylMeasure) = 0 := by
    rw [integral_const_mul]
    have h : (∫ p : Sec07CylModel, sec08H p.2 ∂cylMeasure) = 0 := by
      simpa only [modelH_eq_sec08H] using integral_cylMeasure_modelH
    rw [h, mul_zero]
  have hx : (∫ p : Sec07CylModel, 2 * a ^ 2 * p.2 ^ 2 ∂cylMeasure) = 4 * a ^ 2 := by
    rw [integral_const_mul, integral_cylMeasure_x_sq]
    ring
  rw [hH, hx]
  ring

/-- The quotient-normalized `W` of the model path, using `J = W - (Θ-1)V` with `V = 1`
and `Θ = c - 1`. -/
noncomputable def modelPathWQuot (c a : ℝ) : ℝ := modelPathJ a + (c - 2)

lemma modelPathWQuot_sub_theta {c a : ℝ} (ha : -(1 / 4 : ℝ) < a) :
    modelPathWQuot c a - (c - 1) = modelPathMass a - 1 - 4 * a ^ 2 := by
  unfold modelPathWQuot
  rw [modelPathJ_eq ha, modelPathMass_eq ha]
  ring

/-- The exact model identity of manuscript lines 3805--3850:
`W(g_a,f_a) - Θ = e^{2a}/sqrt(1+4a) - 1 - 4a²`, whose cubic coefficient is `-32/3`. -/
theorem modelPathWQuot_sub_theta_eq {c a : ℝ} (ha : -(1 / 4 : ℝ) < a) :
    modelPathWQuot c a - (c - 1) =
      Real.exp (2 * a) / Real.sqrt (1 + 4 * a) - 1 - 4 * a ^ 2 := by
  rw [modelPathWQuot_sub_theta ha, modelPathMass_eq ha]


/-- The cubic Taylor polynomial `1 + 4a² - (32/3)a³` of the model mass
`e^{2a}/sqrt(1+4a)`; its cubic coefficient is the `-32/3` of `lem:cubic-taylor`. -/
noncomputable def modelPathMassCubic (a : ℝ) : ℝ := 1 + 4 * a ^ 2 - (32 / 3) * a ^ 3

lemma modelPathMass_zero : modelPathMass 0 = 1 := by
  rw [modelPathMass_eq (by norm_num : -(1 / 4 : ℝ) < 0)]
  norm_num

lemma modelPathMassCubic_zero : modelPathMassCubic 0 = 1 := by
  unfold modelPathMassCubic
  norm_num

lemma modelPathWQuot_zero (c : ℝ) : modelPathWQuot c 0 = c - 1 := by
  unfold modelPathWQuot modelPathJ
  have h1 : cylMeasure.real Set.univ = 1 := by
    have h := integral_cylMeasure_one
    rw [integral_const] at h
    simpa using h
  simp [sec08H, h1]
  ring

/-- The fixed statement passes the same `a = 0`, `N = 0` test that the unnormalized
statement fails: it forces the quotient-normalized combination to vanish. -/
theorem cubicTaylorFixed_at_zero
    (h : LemCubicTaylorStatementFixed.{0})
    (Gq : CylDeckGroup.{0}) (G : SmoothRiemannianMetric CylModelI Sec07CylModel)
    (F : Sec07CylModel → ℝ) (hF : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ F) (c R : ℝ)
    (hR : 1 ≤ R) (hc : c = Gq.c)
    (hcomp : CompactSupportMetricPerturbation G)
    (hpot : CompactSupportPotentialPerturbation F c)
    (hsupp : ∃ Kset : Set Sec07CylModel, IsCompact Kset ∧
      (∀ p : Sec07CylModel, p ∉ Kset → modelMetricPerturbation G p = 0) ∧
      (∀ p : Sec07CylModel, p ∉ Kset → modelPotentialError F c p = 0) ∧
      Kset ⊆ {p : Sec07CylModel | |p.2| ≤ R})
    (hinvG : ∀ (γ : Gq.Γ) (p : Sec07CylModel) (v w : TangentSpace CylModelI p),
      modelMetricPerturbation G (γ • p)
        (fun i : Fin 2 => if i = 0
          then mfderiv CylModelI CylModelI (fun q : Sec07CylModel => γ • q) p v
          else mfderiv CylModelI CylModelI (fun q : Sec07CylModel => γ • q) p w) =
        modelMetricPerturbation G p (fun i : Fin 2 => if i = 0 then v else w))
    (hinvF : ∀ (γ : Gq.Γ) (p : Sec07CylModel), modelPotentialError F c (γ • p) =
      modelPotentialError F c p)
    (hsmall : ∀ p : Sec07CylModel, |p.2| ≤ R →
      tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 2
        (fun p => modelMetricPerturbation G p) 2 p ≤ 0 ∧
      scalarJetNormAt (I := CylModelI) (N := Sec07CylModel) cylMetric
        (modelPotentialError F c) (modelPotentialError_contMDiff F c hF) 2 p ≤ 0)
    (hdecompG : ∀ p : Sec07CylModel,
      modelMetricPerturbation G p = (0 : ℝ) • modelK p + modelZeta G 0 p)
    (hdecompF : ∀ p : Sec07CylModel,
      modelPotentialError F c p = 0 * modelH p + modelQ F c 0 p)
    (horth : (∫ p : Sec07CylModel,
      Tensor0SBundle.inner0S (I := CylModelI) (M := Sec07CylModel) cylMetric p 2
        (modelK p) (modelZeta G 0 p) ∂cylMeasure = 0))
    (hN : modelN G F c 0 hF = 0) :
    Gq.theta - modelWQuot Gq G F + (Gq.theta - 1) * (modelMassQuot Gq G F - 1) = 0 := by
  obtain ⟨δ0, C, hδ0, hC, H⟩ := h
  have hmain := (H Gq G F hF c R 0 hR hc hcomp hpot hsupp hinvG hinvF
    (by
      intro p hp
      exact ⟨(hsmall p hp).1.trans hδ0.le, (hsmall p hp).2.trans hδ0.le⟩)
    hdecompG hdecompF horth (by norm_num)).1
  rw [hN] at hmain
  have hzero : |Gq.theta - modelWQuot Gq G F +
      (Gq.theta - 1) * (modelMassQuot Gq G F - 1)| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    simpa using hmain
  exact abs_eq_zero.mp hzero

private lemma sec08_div_identity (a s : ℝ) (hs : s ≠ 0) (hsq : s ^ 2 = 1 + 4 * a) :
    8 * a / ((1 + 4 * a) * s) = 2 * (s ^ 2 - 1) / s ^ 3 := by
  rw [hsq]
  have h1 : (1 + 4 * a) ≠ 0 := by
    intro h1
    have : s ^ 2 = 0 := by rw [hsq, h1]
    exact hs (sq_eq_zero_iff.mp this)
  have h1' : (1 + a * 4) ≠ 0 := by
    rw [show 1 + a * 4 = 1 + 4 * a by ring]
    exact h1
  field_simp [hs, h1]
  rw [hsq]
  field_simp [h1']
  ring

/-- The exact model mass `V(a) = e^{2a}/sqrt(1+4a)` of the warped path
`g_a = dx² + e^{aH}g_S`, `f_a = f̄ + aH`, `H = x² - 2` (manuscript lines 3805--3850). -/
noncomputable def sec08ModelMassFun (a : ℝ) : ℝ :=
  Real.exp (2 * a) * (Real.sqrt (1 + 4 * a))⁻¹

/-- The logarithmic derivative `q(a) = 8a/(1+4a)` of `sec08ModelMassFun`. -/
noncomputable def sec08ModelQFun (a : ℝ) : ℝ := 8 * a / (1 + 4 * a)

private lemma sec08ModelMassFun_hasDerivAt {a : ℝ} (ha : -(1 / 4 : ℝ) < a) :
    HasDerivAt sec08ModelMassFun (sec08ModelMassFun a * sec08ModelQFun a) a := by
  have hg : HasDerivAt (fun a : ℝ => 1 + 4 * a) 4 a := by
    simpa using ((hasDerivAt_id a).const_mul (4 : ℝ)).const_add (1 : ℝ)
  have hgpos : 0 < 1 + 4 * a := by linarith
  have hsne : Real.sqrt (1 + 4 * a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hgpos)
  have hsq : Real.sqrt (1 + 4 * a) ^ 2 = 1 + 4 * a := Real.sq_sqrt hgpos.le
  have hs : HasDerivAt (fun a : ℝ => Real.sqrt (1 + 4 * a))
      (2 / Real.sqrt (1 + 4 * a)) a := by
    have h := hg.sqrt (ne_of_gt hgpos)
    convert h using 1
    field_simp [hsne]
    norm_num
  have hinv : HasDerivAt (fun a : ℝ => (Real.sqrt (1 + 4 * a))⁻¹)
      (-(2 / Real.sqrt (1 + 4 * a)) / (Real.sqrt (1 + 4 * a)) ^ 2) a :=
    hs.inv hsne
  have hexp : HasDerivAt (fun a : ℝ => Real.exp (2 * a))
      (2 * Real.exp (2 * a)) a := by
    have hlin : HasDerivAt (fun a : ℝ => 2 * a) 2 a := by
      simpa using (hasDerivAt_id a).const_mul (2 : ℝ)
    have h := (Real.hasDerivAt_exp (2 * a)).comp a hlin
    convert h using 1
    · rfl
    · rw [mul_comm]
  have hprod := hexp.mul hinv
  convert hprod using 1
  · funext x
    simp [sec08ModelMassFun, Pi.mul_apply]
  · have heq : (2 * Real.exp (2 * a) * (Real.sqrt (1 + 4 * a))⁻¹ +
        Real.exp (2 * a) * (-(2 / Real.sqrt (1 + 4 * a)) / Real.sqrt (1 + 4 * a) ^ 2)) =
        2 * Real.exp (2 * a) / Real.sqrt (1 + 4 * a) -
          2 * Real.exp (2 * a) / (Real.sqrt (1 + 4 * a)) ^ 3 := by
      field_simp [hsne]
      ring
    rw [heq]
    have hkey := sec08_div_identity a (Real.sqrt (1 + 4 * a)) hsne hsq
    calc sec08ModelMassFun a * sec08ModelQFun a
        = Real.exp (2 * a) * (8 * a /
            ((1 + 4 * a) * Real.sqrt (1 + 4 * a))) := by
          unfold sec08ModelMassFun sec08ModelQFun
          field_simp [hsne]
      _ = Real.exp (2 * a) * (2 * (Real.sqrt (1 + 4 * a) ^ 2 - 1) /
            (Real.sqrt (1 + 4 * a)) ^ 3) := by rw [hkey]
      _ = 2 * Real.exp (2 * a) / Real.sqrt (1 + 4 * a) -
            2 * Real.exp (2 * a) / (Real.sqrt (1 + 4 * a)) ^ 3 := by
          field_simp [hsne]
private lemma sec08F_zero : sec08ModelMassFun 0 = 1 := by
  unfold sec08ModelMassFun
  norm_num

private lemma sec08Q_zero : sec08ModelQFun 0 = 0 := by
  unfold sec08ModelQFun
  norm_num

private lemma sec08Q_hasDerivAt (a : ℝ) (ha : -(1 / 4 : ℝ) < a) :
    HasDerivAt sec08ModelQFun (8 / (1 + 4 * a) ^ 2) a := by
  have hden : HasDerivAt (fun a : ℝ => 1 + 4 * a) 4 a := by
    simpa using ((hasDerivAt_id a).const_mul (4 : ℝ)).const_add (1 : ℝ)
  have hpos : (1 + 4 * a : ℝ) ≠ 0 := ne_of_gt (by linarith : 0 < 1 + 4 * a)
  have hnum : HasDerivAt (fun a : ℝ => 8 * a) 8 a := by
    simpa using (hasDerivAt_id a).const_mul (8 : ℝ)
  have h := hnum.div hden hpos
  unfold sec08ModelQFun
  convert h using 1
  field_simp [hpos]
  ring

private lemma sec08Q'_hasDerivAt (a : ℝ) (ha : -(1 / 4 : ℝ) < a) :
    HasDerivAt (fun a : ℝ => 8 / (1 + 4 * a) ^ 2) (-64 / (1 + 4 * a) ^ 3) a := by
  have hden : HasDerivAt (fun a : ℝ => 1 + 4 * a) 4 a := by
    simpa using ((hasDerivAt_id a).const_mul (4 : ℝ)).const_add (1 : ℝ)
  have hpos : (1 + 4 * a : ℝ) ≠ 0 := ne_of_gt (by linarith : 0 < 1 + 4 * a)
  have hpow : HasDerivAt (fun a : ℝ => (1 + 4 * a) ^ 2) (2 * (1 + 4 * a) * 4) a := by
    convert hden.pow 2 using 1
    norm_num
  have h := (hasDerivAt_const (x := a) (c := (8 : ℝ))).div hpow (by positivity)
  convert h using 1
  field_simp [hpos]
  ring

/-- The first derivative `f q` of the model mass, used in the Taylor computation. -/
def sec08G (a : ℝ) : ℝ := sec08ModelMassFun a * sec08ModelQFun a

/-- The right-hand side `g q + f q'` of the second derivative of the model mass. -/
def sec08GradRHS (a : ℝ) : ℝ :=
  sec08G a * sec08ModelQFun a + sec08ModelMassFun a * (8 / (1 + 4 * a) ^ 2)

private lemma sec08G_hasDerivAt {a : ℝ} (ha : -(1 / 4 : ℝ) < a) :
    HasDerivAt sec08G (sec08GradRHS a) a := by
  have h := (sec08ModelMassFun_hasDerivAt ha).mul (sec08Q_hasDerivAt a ha)
  unfold sec08G sec08GradRHS
  convert h using 1
  unfold sec08G
  ring

private lemma sec08G_zero : sec08G 0 = 0 := by
  unfold sec08G sec08ModelMassFun sec08ModelQFun
  norm_num

private lemma sec08Q'_zero : (8 / (1 + 4 * (0 : ℝ)) ^ 2) = 8 := by norm_num

private lemma sec08GradRHS_zero : sec08GradRHS 0 = 8 := by
  unfold sec08GradRHS
  rw [sec08G_zero, sec08Q_zero, sec08Q'_zero, sec08F_zero]
  norm_num

private lemma sec08G_hasDerivAt_zero : HasDerivAt sec08G 8 0 := by
  have h := sec08G_hasDerivAt (by norm_num : -(1 / 4 : ℝ) < 0)
  rwa [sec08GradRHS_zero] at h

private lemma sec08GradRHS_hasDerivAt {a : ℝ} (ha : -(1 / 4 : ℝ) < a) :
    HasDerivAt sec08GradRHS
      (sec08GradRHS a * sec08ModelQFun a + sec08G a * (8 / (1 + 4 * a) ^ 2) +
        (sec08ModelMassFun a * sec08ModelQFun a) * (8 / (1 + 4 * a) ^ 2) +
        sec08ModelMassFun a * (-64 / (1 + 4 * a) ^ 3)) a := by
  have h1 := (sec08G_hasDerivAt ha).mul (sec08Q_hasDerivAt a ha)
  have h2 := (sec08ModelMassFun_hasDerivAt ha).mul (sec08Q'_hasDerivAt a ha)
  have h := h1.add h2
  unfold sec08GradRHS sec08G
  convert h using 1
  · funext x
    simp only [sec08G, Pi.add_apply, Pi.mul_apply]
  · unfold sec08GradRHS sec08G
    ring

private lemma sec08GradRHS_hasDerivAt_zero : HasDerivAt sec08GradRHS (-64) 0 := by
  have h := sec08GradRHS_hasDerivAt (by norm_num : -(1 / 4 : ℝ) < 0)
  have hval : sec08GradRHS 0 * sec08ModelQFun 0 + sec08G 0 * (8 / (1 + 4 * (0:ℝ)) ^ 2) +
        (sec08ModelMassFun 0 * sec08ModelQFun 0) * (8 / (1 + 4 * (0:ℝ)) ^ 2) +
        sec08ModelMassFun 0 * (-64 / (1 + 4 * (0:ℝ)) ^ 3) = -64 := by
    rw [sec08GradRHS_zero, sec08Q_zero, sec08G_zero, sec08F_zero, sec08Q'_zero]
    norm_num
  rwa [hval] at h

private lemma sec08_iteratedDeriv_two_eq (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]

private lemma sec08_iteratedDeriv_three_eq (f : ℝ → ℝ) :
    iteratedDeriv 3 f = deriv (deriv (deriv f)) := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, iteratedDeriv_succ, sec08_iteratedDeriv_two_eq]

private lemma sec08_deriv_f_eq_g : deriv sec08ModelMassFun =ᶠ[𝓝 0] sec08G := by
  filter_upwards [Ioi_mem_nhds (by norm_num : -(1 / 4 : ℝ) < 0)] with a ha
  exact (sec08ModelMassFun_hasDerivAt ha).deriv

private lemma sec08_deriv_g_eq_rhs : deriv sec08G =ᶠ[𝓝 0] sec08GradRHS := by
  filter_upwards [Ioi_mem_nhds (by norm_num : -(1 / 4 : ℝ) < 0)] with a ha
  exact (sec08G_hasDerivAt ha).deriv

private lemma sec08_deriv_f_zero : deriv sec08ModelMassFun 0 = 0 := by
  have h := (sec08ModelMassFun_hasDerivAt (by norm_num : -(1 / 4 : ℝ) < 0)).deriv
  rw [sec08F_zero, sec08Q_zero] at h
  simpa using h

private lemma sec08_iteratedDeriv_two : iteratedDeriv 2 sec08ModelMassFun 0 = 8 := by
  have h := (sec08_deriv_f_eq_g).deriv_eq
  rw [sec08_iteratedDeriv_two_eq, h]
  exact (sec08G_hasDerivAt_zero).deriv

private lemma sec08_iteratedDeriv_three : iteratedDeriv 3 sec08ModelMassFun 0 = -64 := by
  have h1d : deriv (deriv sec08ModelMassFun) =ᶠ[𝓝 0] deriv sec08G :=
    (sec08_deriv_f_eq_g).deriv
  have e1 : deriv (deriv (deriv sec08ModelMassFun)) 0 = deriv (deriv sec08G) 0 :=
    h1d.deriv_eq
  have e2 : deriv (deriv sec08G) 0 = deriv sec08GradRHS 0 :=
    (sec08_deriv_g_eq_rhs).deriv_eq
  rw [sec08_iteratedDeriv_three_eq, e1, e2]
  exact (sec08GradRHS_hasDerivAt_zero).deriv

theorem sec08ModelMassFun_taylor_coeffs :
    sec08ModelMassFun 0 = 1 ∧
      deriv sec08ModelMassFun 0 = 0 ∧
      iteratedDeriv 2 sec08ModelMassFun 0 = 8 ∧
      iteratedDeriv 3 sec08ModelMassFun 0 = -64 :=
  ⟨sec08F_zero, sec08_deriv_f_zero, sec08_iteratedDeriv_two, sec08_iteratedDeriv_three⟩


private lemma modelPathMass_eventuallyEq_fun : modelPathMass =ᶠ[𝓝 0] sec08ModelMassFun := by
  filter_upwards [Ioi_mem_nhds (by norm_num : -(1 / 4 : ℝ) < 0)] with a ha
  rw [modelPathMass_eq ha]
  unfold sec08ModelMassFun
  rw [div_eq_mul_inv]

theorem modelPathMass_taylor_coeffs :
    modelPathMass 0 = 1 ∧
      deriv modelPathMass 0 = 0 ∧
      iteratedDeriv 2 modelPathMass 0 = 8 ∧
      iteratedDeriv 3 modelPathMass 0 = -64 := by
  have hev := modelPathMass_eventuallyEq_fun
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hev.eq_of_nhds, sec08F_zero]
  · rw [hev.deriv_eq, sec08_deriv_f_zero]
  · rw [hev.iteratedDeriv_eq 2, sec08_iteratedDeriv_two]
  · rw [hev.iteratedDeriv_eq 3, sec08_iteratedDeriv_three]

/-- The cubic Taylor polynomial of `modelPathMass` with exact coefficients
`1, 0, 8/2 = 4, -64/6 = -32/3`; this is `1 + 4a² - (32/3)a³`. -/
theorem modelPathMass_cubicTaylor :
    modelPathMassCubic =
      fun a : ℝ => modelPathMass 0 + deriv modelPathMass 0 * a +
        (iteratedDeriv 2 modelPathMass 0 / 2) * a ^ 2 +
          (iteratedDeriv 3 modelPathMass 0 / 6) * a ^ 3 := by
  funext a
  obtain ⟨h0, h1, h2, h3⟩ := modelPathMass_taylor_coeffs
  rw [h0, h1, h2, h3]
  unfold modelPathMassCubic
  norm_num
  ring
lemma sec08_taylorWithinEval_three {f : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hf0 : ContDiffAt ℝ 4 f 0) :
    taylorWithinEval f 3 (Set.uIcc 0 a) 0 a =
      f 0 + deriv f 0 * a + (iteratedDeriv 2 f 0 / 2) * a ^ 2 +
        (iteratedDeriv 3 f 0 / 6) * a ^ 3 := by
  have hdiff : UniqueDiffOn ℝ (Set.uIcc 0 a) := uniqueDiffOn_uIcc ha.symm
  have h0 : (0 : ℝ) ∈ Set.uIcc 0 a := by simp [Set.uIcc]
  have e1 : derivWithin f (Set.uIcc 0 a) 0 = deriv f 0 :=
    (hf0.differentiableAt (by simp)).derivWithin (hdiff 0 h0)
  have e2 : iteratedDerivWithin 2 f (Set.uIcc 0 a) 0 = iteratedDeriv 2 f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hdiff (hf0.of_le (by norm_num)) h0
  have e3 : iteratedDerivWithin 3 f (Set.uIcc 0 a) 0 = iteratedDeriv 3 f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hdiff (hf0.of_le (by norm_num)) h0
  simp only [taylorWithinEval_succ, taylor_within_zero_eval]
  norm_num
  rw [e1, e2, e3]
  ring

lemma sec08ModelMassFun_contDiffOn :
    ContDiffOn ℝ 4 sec08ModelMassFun (Set.Icc (-(1 / 8) : ℝ) (1 / 8)) := by
  have hlin : ContDiffOn ℝ 4 (fun a : ℝ => 1 + 4 * a)
      (Set.Icc (-(1 / 8) : ℝ) (1 / 8)) := by fun_prop
  have hne : ∀ x ∈ Set.Icc (-(1 / 8) : ℝ) (1 / 8), 1 + 4 * x ≠ 0 := by
    intro x hx
    nlinarith [hx.1, hx.2]
  have hsqrt : ContDiffOn ℝ 4 (fun a : ℝ => Real.sqrt (1 + 4 * a))
      (Set.Icc (-(1 / 8) : ℝ) (1 / 8)) := hlin.sqrt hne
  have hsqrtne : ∀ x ∈ Set.Icc (-(1 / 8) : ℝ) (1 / 8),
      Real.sqrt (1 + 4 * x) ≠ 0 := by
    intro x hx
    exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2]))
  have hinv : ContDiffOn ℝ 4 (fun a : ℝ => (Real.sqrt (1 + 4 * a))⁻¹)
      (Set.Icc (-(1 / 8) : ℝ) (1 / 8)) := hsqrt.inv hsqrtne
  have hexp : ContDiffOn ℝ 4 (fun a : ℝ => Real.exp (2 * a))
      (Set.Icc (-(1 / 8) : ℝ) (1 / 8)) := by fun_prop
  unfold sec08ModelMassFun
  exact hexp.mul hinv

theorem sec08ModelMassFun_cubicTaylor_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, |a| ≤ 1 / 8 →
      |sec08ModelMassFun a - (1 + 4 * a ^ 2 - (32 / 3) * a ^ 3)| ≤ C * |a| ^ 4 := by
  have hOn : ContDiffOn ℝ 4 sec08ModelMassFun
      (Set.Icc (-(1 / 8) : ℝ) (1 / 8)) := sec08ModelMassFun_contDiffOn
  have hUniq : UniqueDiffOn ℝ (Set.Icc (-(1 / 8) : ℝ) (1 / 8)) :=
    uniqueDiffOn_Icc (by norm_num : (-(1 / 8) : ℝ) < 1 / 8)
  have hcont : ContinuousOn
      (iteratedDerivWithin 4 sec08ModelMassFun (Set.Icc (-(1 / 8) : ℝ) (1 / 8)))
      (Set.Icc (-(1 / 8) : ℝ) (1 / 8)) :=
    hOn.continuousOn_iteratedDerivWithin (by norm_num) hUniq
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨|C| / 24 + 1, by positivity, ?_⟩
  intro a ha
  have hf0 : ContDiffAt ℝ 4 sec08ModelMassFun 0 :=
    hOn.contDiffAt (Icc_mem_nhds (by norm_num : (-(1 / 8) : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 8))
  rcases eq_or_ne a 0 with rfl | ha0
  · norm_num [sec08ModelMassFun]
  have hsub : Set.uIcc 0 a ⊆ Set.Icc (-(1 / 8) : ℝ) (1 / 8) := by
    intro x hx
    have habs := abs_le.mp ha
    by_cases hnonneg : 0 ≤ a
    · rw [Set.uIcc_of_le hnonneg] at hx
      constructor <;> linarith [hx.1, hx.2, habs.1, habs.2]
    · have hneg : a < 0 := lt_of_not_ge hnonneg
      rw [Set.uIcc_of_ge (le_of_lt hneg)] at hx
      constructor <;> linarith [hx.1, hx.2, habs.1, habs.2]
  have hOn' : ContDiffOn ℝ 4 sec08ModelMassFun (Set.uIcc 0 a) := hOn.mono hsub
  obtain ⟨x', hx', hEq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := sec08ModelMassFun) (x := a) (x₀ := 0) (n := 3) (Ne.symm ha0) hOn'
  have hx'big : x' ∈ Set.Icc (-(1 / 8) : ℝ) (1 / 8) := hsub (Set.uIoo_subset_uIcc_self hx')
  have hx'int : x' ∈ Set.Ioo (-(1 / 8) : ℝ) (1 / 8) := by
    have habs := abs_le.mp ha
    have habs1 := habs.1
    have habs2 := habs.2
    rcases hx' with ⟨h1, h2⟩
    by_cases hnonneg : 0 ≤ a
    · rw [min_eq_left hnonneg] at h1
      rw [max_eq_right hnonneg] at h2
      constructor <;> linarith
    · have hneg : a < 0 := lt_of_not_ge hnonneg
      rw [min_eq_right (le_of_lt hneg)] at h1
      rw [max_eq_left (le_of_lt hneg)] at h2
      constructor <;> linarith
  have hx'ct : ContDiffAt ℝ 4 sec08ModelMassFun x' :=
    hOn.contDiffAt (Icc_mem_nhds hx'int.1 hx'int.2)
  have hderiv : iteratedDeriv 4 sec08ModelMassFun x' =
      iteratedDerivWithin 4 sec08ModelMassFun (Set.Icc (-(1 / 8) : ℝ) (1 / 8)) x' := by
    exact (iteratedDerivWithin_eq_iteratedDeriv hUniq hx'ct hx'big).symm
  have hbound : |iteratedDeriv 4 sec08ModelMassFun x'| ≤ C := by
    have := hC x' hx'big
    rwa [← hderiv] at this
  have hpoly := sec08_taylorWithinEval_three (f := sec08ModelMassFun) ha0 hf0
  rw [hpoly] at hEq
  have hpoly2 : sec08ModelMassFun a - (1 + 4 * a ^ 2 - (32 / 3) * a ^ 3) =
      iteratedDeriv 4 sec08ModelMassFun x' * a ^ 4 / 24 := by
    have hEq' := hEq
    obtain ⟨h0, h1, h2, h3⟩ := sec08ModelMassFun_taylor_coeffs
    rw [h0, h1, h2, h3] at hEq'
    norm_num at hEq'
    convert hEq' using 1
  have hCnn : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (by norm_num))
  rw [hpoly2]
  have hstep : |iteratedDeriv 4 sec08ModelMassFun x' * a ^ 4 / 24| =
      |iteratedDeriv 4 sec08ModelMassFun x'| * |a| ^ 4 / 24 := by
    rw [abs_div, abs_mul, abs_pow]
    norm_num
  rw [hstep]
  have ha4 : 0 ≤ |a| ^ 4 := pow_nonneg (abs_nonneg a) 4
  have h1 : |iteratedDeriv 4 sec08ModelMassFun x'| * |a| ^ 4 / 24 ≤ C * |a| ^ 4 / 24 := by
    gcongr
  have h2 : C * |a| ^ 4 / 24 ≤ (|C| / 24 + 1) * |a| ^ 4 := by
    have hCabs : C ≤ |C| := le_abs_self C
    nlinarith [ha4, hCabs]
  exact h1.trans h2

theorem modelPathMass_cubicTaylor_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, |a| ≤ 1 / 8 →
      |modelPathMass a - (1 + 4 * a ^ 2 - (32 / 3) * a ^ 3)| ≤ C * |a| ^ 4 := by
  obtain ⟨C, hC, hbound⟩ := sec08ModelMassFun_cubicTaylor_remainder
  refine ⟨C, hC, ?_⟩
  intro a ha
  have heq : modelPathMass a = sec08ModelMassFun a := by
    have habs := abs_le.mp ha
    rw [modelPathMass_eq (by linarith)]
    unfold sec08ModelMassFun
    rw [div_eq_mul_inv]
  rw [heq]
  exact hbound a ha

theorem modelPathWQuot_cubicTaylor_remainder (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, |a| ≤ 1 / 8 →
      |modelPathWQuot c a - (c - 1) + (32 / 3) * a ^ 3| ≤ C * |a| ^ 4 := by
  obtain ⟨C, hC, hbound⟩ := modelPathMass_cubicTaylor_remainder
  refine ⟨C, hC, ?_⟩
  intro a ha
  have hW := modelPathWQuot_sub_theta (c := c) (a := a) (by
    have habs := abs_le.mp ha
    linarith)
  have hM := hbound a ha
  have heq : modelPathWQuot c a - (c - 1) + (32 / 3) * a ^ 3 =
      modelPathMass a - (1 + 4 * a ^ 2 - (32 / 3) * a ^ 3) := by
    rw [hW]
    ring
  rwa [heq]

/-- The scalar `1/|Γ|` converting the cover measure to the quotient measure (for invariant
data the quotient volume is the cover volume divided by `|Γ|`). -/
noncomputable def quotientScale (Gq : CylDeckGroup.{u}) : ℝ≥0∞ :=
  ENNReal.ofReal ((Nat.card Gq.Γ : ℝ)⁻¹)

lemma quotientScale_toReal (Gq : CylDeckGroup.{u}) :
    (quotientScale Gq).toReal = (Nat.card Gq.Γ : ℝ)⁻¹ := by
  unfold quotientScale
  rw [ENNReal.toReal_ofReal]
  positivity

lemma modelMassQuot_eq_scaledIntegral (Gq : CylDeckGroup.{u})
    (G : SmoothRiemannianMetric CylModelI Sec07CylModel) (F : Sec07CylModel → ℝ) :
    modelMassQuot Gq G F =
      (4 * Real.pi) ^ (-(3 / 2 : ℝ)) *
        ∫ p : Sec07CylModel, Real.exp (-(F p)) ∂
          (quotientScale Gq • riemannianVolumeMeasure (I := CylModelI)
            (M := Sec07CylModel) G) := by
  unfold modelMassQuot modelMass
  rw [integral_smul_measure]
  simp only [quotientScale_toReal]
  have hd : (Nat.card Gq.Γ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Gq.Γ)).ne'
  rw [smul_eq_mul]
  field_simp [hd]



lemma perelmanWeightedMeasure_smul_measure {α : Type*} [MeasurableSpace α]
    (c : ℝ≥0∞) (μ : Measure α) (n : ℕ) (tau : ℝ) (F : α → ℝ) :
    DifferentialGeometry.RicciFlow.Entropy.perelmanWeightedMeasure (c • μ) n tau F =
      c • DifferentialGeometry.RicciFlow.Entropy.perelmanWeightedMeasure μ n tau F := by
  unfold DifferentialGeometry.RicciFlow.Entropy.perelmanWeightedMeasure
  exact withDensity_smul_measure c _

lemma integral_perelmanWeightedMeasure_smul_measure {α : Type*} [MeasurableSpace α]
    (c : ℝ≥0∞) (μ : Measure α) (n : ℕ) (tau : ℝ) (F b : α → ℝ) :
    (∫ x, b x ∂DifferentialGeometry.RicciFlow.Entropy.perelmanWeightedMeasure
        (c • μ) n tau F) =
      c.toReal * ∫ x, b x ∂DifferentialGeometry.RicciFlow.Entropy.perelmanWeightedMeasure
        μ n tau F := by
  rw [perelmanWeightedMeasure_smul_measure, integral_smul_measure, smul_eq_mul]
/-- On the positive slow branch, `ρ = s u` tends to `1/4` (the slow alternative of the
scalar Riccati dichotomy). -/
theorem sec08_rho_tendsto_slow {u : ℝ → ℝ} {s0 : ℝ}
    (hu : ∀ s : ℝ, s0 ≤ s → HasDerivAt u (-4 * (u s) ^ 2) s)
    (hne : ∀ s : ℝ, s0 ≤ s → u s ≠ 0)
    (hpos : 0 < u s0) :
    Tendsto (fun s : ℝ => s * u s) atTop (𝓝 (1 / 4)) := by
  obtain ⟨c, hc, hval⟩ := sec08_bernoulli_positive_slow hu hne hpos
  have hden : Tendsto (fun s : ℝ => s - c) atTop atTop :=
    le_of_eq (map_sub_atTop_eq c)
  have hinv : Tendsto (fun s : ℝ => (s - c)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hcdiv : Tendsto (fun s : ℝ => c * (s - c)⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul c
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim : Tendsto (fun s : ℝ => (1 / 4 : ℝ) * (1 + c * (s - c)⁻¹))
      atTop (𝓝 (1 / 4)) := by
    simpa using (hone.add hcdiv).const_mul (1 / 4 : ℝ)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop s0] with s hs
  have hsc : s - c ≠ 0 := by linarith
  rw [(hval s hs).1]
  field_simp [hsc]
  ring

/-- On the neutral solution `u ≡ 0`, `ρ = s u` tends to `0` (the neutral alternative). -/
theorem sec08_rho_tendsto_neutral {u : ℝ → ℝ} {s0 : ℝ}
    (hzero : ∀ s : ℝ, s0 ≤ s → u s = 0) :
    Tendsto (fun s : ℝ => s * u s) atTop (𝓝 0) := by
  have h : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop s0] with s hs
  rw [hzero s hs]
  ring
set_option backward.isDefEq.respectTransparency false

/-- The warp factor `e^{aH/2}` of the model path `g_a = dx² + e^{aH}g_S`. -/
noncomputable def pWarp (a x : ℝ) : ℝ := Real.exp (a * sec08H x / 2)
lemma pWarp_cd (a : ℝ) : ContDiff ℝ ∞ (pWarp a) := by unfold pWarp sec08H; fun_prop
lemma pWarp_pos (a x : ℝ) : 0 < pWarp a x := by unfold pWarp; positivity

lemma pWarp_deriv (a x : ℝ) : deriv (pWarp a) x = a * x * pWarp a x := by
  have hexp : HasDerivAt (fun y : ℝ => a * (y ^ 2 - 2) / 2) (a * x) x := by
    have h : HasDerivAt (fun y : ℝ => a * (y ^ 2 - 2) / 2) (a * (2 * x) / 2) x := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 - 2) (2 * x) x := by
        simpa using ((hasDerivAt_id x).pow 2).sub_const 2
      exact h1.const_mul a |>.div_const 2
    convert h using 1
    ring
  have hfun : pWarp a = Real.exp ∘ fun y : ℝ => a * (y ^ 2 - 2) / 2 := by
    funext y
    simp only [Function.comp_apply, pWarp, sec08H]
  rw [hfun]
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    ((Real.hasDerivAt_exp (a * (x ^ 2 - 2) / 2)).comp x hexp).deriv

lemma pWarp_deriv2 (a x : ℝ) :
    deriv (deriv (pWarp a)) x = a * (1 + a * x ^ 2) * pWarp a x := by
  have h1 : ∀ y : ℝ, deriv (pWarp a) y = a * y * pWarp a y := pWarp_deriv a
  rw [show deriv (deriv (pWarp a)) x = deriv (fun y => a * y * pWarp a y) x by
    congr 1; funext y; rw [h1 y]]
  have hexp : HasDerivAt (fun y : ℝ => a * y * pWarp a y)
      (a * pWarp a x + (a * x) * (a * x * pWarp a x)) x := by
    have hy : HasDerivAt (fun y : ℝ => a * y) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have hdiff : DifferentiableAt ℝ (pWarp a) x := by
      unfold pWarp sec08H
      fun_prop
    have hp0 : HasDerivAt (pWarp a) (deriv (pWarp a) x) x :=
      hasDerivAt_deriv_iff.mpr hdiff
    have hp : HasDerivAt (pWarp a) (a * x * pWarp a x) x := by
      rwa [pWarp_deriv] at hp0
    exact hy.mul hp
  rw [hexp.deriv]
  ring

lemma pWarp_sq (a x : ℝ) : pWarp a x ^ 2 = Real.exp (a * sec08H x) := by
  unfold pWarp
  rw [← Real.exp_nat_mul]
  congr 1
  ring
/-- The warped cylinder metric `g_a = dx² + e^{aH}g_S` on `S² × ℝ`, realized as
`warpedCylinderMetric` with warp `e^{aH/2}`. -/
noncomputable def pMet (a : ℝ) : SmoothRiemannianMetric CylModelI Sec07CylModel :=
  warpedCylinderMetric (pWarp a) (pWarp_cd a) (pWarp_pos a)
lemma pMet_inner (a : ℝ) (p : Sec07CylModel) (v w : TangentSpace CylModelI p) :
    (pMet a).inner p v w =
      v.2 * w.2 + pWarp a p.2 ^ 2 * cylinderSphereMetric.inner p.1 v.1 w.1 := by
  rcases p with ⟨y, x⟩
  rw [pMet, warpedCylinderMetric, Diffeomorph.pullbackMetricCross_inner]
  change (warpedCylinderBaseMetric (pWarp a) (pWarp_cd a) (pWarp_pos a)).inner (x, y)
      (mfderiv WarpedCylinderModel WarpedCylinderBaseModel
        (Prod.swap : WarpedCylinder → WarpedCylinderBase) (y, x) v)
      (mfderiv WarpedCylinderModel WarpedCylinderBaseModel
        (Prod.swap : WarpedCylinder → WarpedCylinderBase) (y, x) w) =
    v.2 * w.2 + pWarp a x ^ 2 * cylinderSphereMetric.inner y v.1 w.1
  rw [mfderiv_swap_warpedCylinder_apply, mfderiv_swap_warpedCylinder_apply]
  exact warpedCylinderBase_inner_pair (pWarp a) (pWarp_cd a)
    (pWarp_pos a) x y v.2 w.2 v.1 w.1
/-- The scalar curvature of the warped path metric `g_a = dx² + e^{aH}g_S`. -/
lemma pMet_scalar (a : ℝ) (p : Sec07CylModel) :
    metricScalarAt (I := CylModelI) (M := Sec07CylModel) (pMet a) p =
      Real.exp (-(a * sec08H p.2)) - 4 * a - 6 * a ^ 2 * p.2 ^ 2 := by
  rw [pMet, DifferentialGeometry.Geometry.Curvature.metricScalarAt_warpedCylinderMetric]
  have hpos : 0 < pWarp a p.2 := pWarp_pos a p.2
  have hne : pWarp a p.2 ≠ 0 := ne_of_gt hpos
  rw [pWarp_deriv2, pWarp_deriv, pWarp_sq]
  have hexp : Real.exp (a * sec08H p.2) ≠ 0 := Real.exp_ne_zero _
  rw [show Real.exp (-(a * sec08H p.2)) =
      (Real.exp (a * sec08H p.2))⁻¹ by rw [Real.exp_neg]]
  field_simp [hne, hexp]
  ring

/-- The axial coordinate is a unit-speed coordinate for every warped path metric. -/
lemma pMet_axis_unit (a : ℝ) (p : Sec07CylModel) :
    (pMet a).inner p (cylinderAxis p) (cylinderAxis p) = 1 := by
  have haxis : cylinderAxis p =
      (show TangentSpace CylModelI p from
        ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) := rfl
  rw [haxis, pMet_inner]
  simp

/-- The gradient of the height function for `g_a` is the axial unit vector. -/
lemma pMet_gradFun_height (a : ℝ) (p : Sec07CylModel) :
    gradFun (I := CylModelI) (M := Sec07CylModel) (pMet a) Prod.snd p = cylinderAxis p := by
  exact DifferentialGeometry.Geometry.Metric.WarpedProduct.gradFun_height
    (h := cylinderSphereMetric) (G := pMet a) (fun x : ℝ => pWarp a x ^ 2)
    (fun q v w => pMet_inner a q v w) p

/-- For a radial function, the squared gradient norm in `g_a` is the square of its
one-dimensional derivative, because the axial coefficient is one. -/
lemma pMet_normGradSq_radial (a : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (p : Sec07CylModel) :
    normGradSqFun (I := CylModelI) (M := Sec07CylModel) (pMet a)
      (fun q : Sec07CylModel => φ q.2) p = deriv φ p.2 ^ 2 := by
  rw [normGradSqFun_def]
  rw [DifferentialGeometry.Geometry.Operator.gradFun_comp (pMet a)
    ((hφ.differentiable (by simp)) p.2) mdifferentiableAt_snd]
  rw [pMet_gradFun_height]
  rw [((pMet a).inner p).map_smul (deriv φ p.2) (cylinderAxis p), smul_apply,
    ((pMet a).inner p (cylinderAxis p)).map_smul (deriv φ p.2) (cylinderAxis p),
    pMet_axis_unit]
  simp only [smul_eq_mul, mul_one, pow_two]

/-- The radial model potential `f_a = c + x²/4 + aH` has gradient norm
`x² (1/2 + 2a)²` in the warped path metric. -/
lemma pMet_normGradSq_potential (a c : ℝ) (p : Sec07CylModel) :
    normGradSqFun (I := CylModelI) (M := Sec07CylModel) (pMet a)
      (fun q : Sec07CylModel => c + q.2 ^ 2 / 4 + a * sec08H q.2) p =
        p.2 ^ 2 * (1 / 2 + 2 * a) ^ 2 := by
  have hfun : (fun q : Sec07CylModel => c + q.2 ^ 2 / 4 + a * sec08H q.2) =
      fun q : Sec07CylModel => (fun x : ℝ => c + x ^ 2 / 4 + a * (x ^ 2 - 2)) q.2 := by
    funext q
    simp [sec08H]
  rw [hfun]
  change normGradSqFun (I := CylModelI) (M := Sec07CylModel) (pMet a)
      (fun q : Sec07CylModel =>
        (fun x : ℝ => c + x ^ 2 / 4 + a * (x ^ 2 - 2)) q.2) p =
    p.2 ^ 2 * (1 / 2 + 2 * a) ^ 2
  have hderiv : deriv (fun x : ℝ => c + x ^ 2 / 4 + a * (x ^ 2 - 2)) p.2 =
      p.2 * (1 / 2 + 2 * a) := by
    have h : HasDerivAt (fun x : ℝ => c + x ^ 2 / 4 + a * (x ^ 2 - 2))
        (p.2 / 2 + a * (2 * p.2)) p.2 := by
      have h1 : HasDerivAt (fun x : ℝ => c + x ^ 2 / 4) (p.2 / 2) p.2 := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * p.2) p.2 := by
          simpa using (hasDerivAt_pow (𝕜 := ℝ) 2 p.2)
        convert (hsq.div_const 4).const_add c using 1
        ring
      have h2 : HasDerivAt (fun x : ℝ => a * (x ^ 2 - 2)) (a * (2 * p.2)) p.2 := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2 - 2) (2 * p.2) p.2 := by
          simpa using (hasDerivAt_pow (𝕜 := ℝ) 2 p.2).sub_const 2
        exact hsq.const_mul a
      exact h1.add h2
    rw [h.deriv]
    ring
  rw [pMet_normGradSq_radial a (fun x : ℝ => c + x ^ 2 / 4 + a * (x ^ 2 - 2))
    (by fun_prop) p, hderiv]
  ring

lemma pWarp_zero (x : ℝ) : pWarp 0 x = 1 := by
  unfold pWarp sec08H
  ring_nf
  exact Real.exp_zero

/-- The volume density of `g_a` relative to `g_0` is `e^{aH}`. -/
lemma pMet_density_zero (a : ℝ) (p : Sec07CylModel) :
    riemannianVolumeDensity (pMet 0) (pMet a) p = Real.exp (a * sec08H p.2) := by
  rw [riemannianVolumeDensity_apply_of_mem_chart_source _ _ p (mem_chart_source _ p)]
  let w : ℝ := pWarp a p.2
  let L : TangentSpace CylModelI p →ₗ[ℝ] TangentSpace CylModelI p :=
    (w • (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))).prodMap
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have hdet : L.det = w ^ 2 := by
    change LinearMap.det ((w • (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2))).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = w ^ 2
    rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
    norm_num [Module.finrank_fin_fun]
  have hL : ∀ v w' : TangentSpace CylModelI p,
      (pMet a).inner p v w' = (pMet 0).inner p (L v) (L w') := by
    intro v w'
    rw [pMet_inner, pMet_inner]
    rw [show v = (v.1, v.2) from rfl, show w' = (w'.1, w'.2) from rfl]
    have hv : L (v.1, v.2) = (w • v.1, v.2) := rfl
    have hw' : L (w'.1, w'.2) = (w • w'.1, w'.2) := rfl
    rw [hv, hw']
    simp [pWarp_zero, smul_eq_mul]
    ring
  have hratio := chartDensity_eq_abs_det_mul_of_inner_eq
    (pMet 0) (pMet a) p p (mem_chart_source _ p) L hL
  rw [hratio]
  have hwpos : 0 ≤ w := by unfold w pWarp; positivity
  rw [hdet, abs_of_nonneg (sq_nonneg w)]
  have hc : chartDensity (pMet 0) p p ≠ 0 :=
    ne_of_gt (chartDensity_pos _ _ (mem_chart_source _ p))
  field_simp [hc]
  unfold w pWarp
  rw [← Real.exp_nat_mul]
  congr 1
  ring

lemma cylMetric_eq_roundCylinderMetric : cylMetric =
    DifferentialGeometry.Geometry.Metric.roundCylinderMetric
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rcases x with ⟨y, x⟩
  rw [cylMetric, roundThreeCylinderShrinkerMetric]
  change ((roundTwoSphereShrinkerMetric.prod (euclideanMetric (E := ℝ))).inner (y, x) v w) =
    ((DifferentialGeometry.Geometry.Metric.roundCylinderMetric
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner (y, x) v w)
  rw [SmoothRiemannianMetric.prod_inner,
    DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner]
  rw [roundTwoSphereShrinkerMetric, roundSphereShrinkerMetric, scaleMetric_inner,
    roundSphereShrinkerRadius_sq (by decide : 2 ≤ 2)]
  simp [euclideanMetric_inner, roundMetric_inner]
  ring

lemma pMet_zero_eq_cylMetric : pMet 0 = cylMetric := by
  have hfun : pWarp 0 = fun _ : ℝ => 1 := by
    funext x
    exact pWarp_zero x
  have hpath : pMet 0 =
      warpedCylinderMetric (fun _ : ℝ => 1) contDiff_const (fun _ => zero_lt_one) := by
    unfold pMet
    convert rfl using 2
    exact hfun.symm
  rw [hpath, warpedCylinderMetric_one_eq_roundCylinderMetric,
    ← cylMetric_eq_roundCylinderMetric]

/-- The volume density of `g_a` relative to the round cylinder metric is `e^{aH}`. -/
lemma pMet_density (a : ℝ) (p : Sec07CylModel) :
    riemannianVolumeDensity cylMetric (pMet a) p = Real.exp (a * sec08H p.2) := by
  rw [← pMet_zero_eq_cylMetric]
  exact pMet_density_zero a p

/-- The Riemannian volume measure of `g_a` is `e^{aH}` times the round-cylinder measure. -/
lemma pMet_volume (a : ℝ) :
    riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) (pMet a) =
      (riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) cylMetric).withDensity
        (fun p => ENNReal.ofReal (Real.exp (a * sec08H p.2))) := by
  rw [riemannianVolumeMeasure_eq_withDensity cylMetric (pMet a)]
  congr 1
  funext p
  rw [pMet_density]



lemma pMet_perelmanDensity_mul (a c : ℝ) (p : Sec07CylModel) :
    ENNReal.ofReal (Real.exp (a * sec08H p.2)) *
        ENNReal.ofReal (perelmanDensity 3 1
          (fun q : Sec07CylModel => c + q.2 ^ 2 / 4 + a * sec08H q.2) p) =
      ENNReal.ofReal (2 * Real.exp (-c) * cylDensity p) := by
  rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
  congr 1
  have hd := perelmanDensity_cylPotential_zero p
  unfold perelmanDensity at hd ⊢
  have hd' : perelmanDensityPrefactor 3 1 * Real.exp (-(0 + p.2 ^ 2 / 4)) =
      2 * cylDensity p := by
    simpa [cylPotential] using hd
  have hexp : Real.exp (a * sec08H p.2) *
      Real.exp (-(c + p.2 ^ 2 / 4 + a * sec08H p.2)) =
      Real.exp (-c) * Real.exp (-(0 + p.2 ^ 2 / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc Real.exp (a * sec08H p.2) *
        (perelmanDensityPrefactor 3 1 *
          Real.exp (-(c + p.2 ^ 2 / 4 + a * sec08H p.2)))
      = perelmanDensityPrefactor 3 1 *
          (Real.exp (a * sec08H p.2) *
            Real.exp (-(c + p.2 ^ 2 / 4 + a * sec08H p.2))) := by ring
    _ = perelmanDensityPrefactor 3 1 *
          (Real.exp (-c) * Real.exp (-(0 + p.2 ^ 2 / 4))) := by rw [hexp]
    _ = Real.exp (-c) *
          (perelmanDensityPrefactor 3 1 * Real.exp (-(0 + p.2 ^ 2 / 4))) := by ring
    _ = Real.exp (-c) * (2 * cylDensity p) := by rw [hd']
    _ = 2 * Real.exp (-c) * cylDensity p := by ring

/-- The Perelman weighted measure of the warped path pair `(g_a, f_a)` is the
`a`-independent multiple `2e^{-c}` of the model probability `μ`. -/
lemma perelman_pMet_potential (a c : ℝ) :
    perelmanWeightedMeasure
        (riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) (pMet a))
        3 1 (fun p : Sec07CylModel => c + p.2 ^ 2 / 4 + a * sec08H p.2) =
      ENNReal.ofReal (2 * Real.exp (-c)) • cylMeasure := by
  have hvol : Measurable (fun p : Sec07CylModel =>
      ENNReal.ofReal (Real.exp (a * sec08H p.2))) := by
    apply ENNReal.measurable_ofReal.comp
    unfold sec08H
    fun_prop
  have hper : Measurable (fun p : Sec07CylModel =>
      ENNReal.ofReal (perelmanDensity 3 1
        (fun q : Sec07CylModel => c + q.2 ^ 2 / 4 + a * sec08H q.2) p)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold perelmanDensity perelmanDensityPrefactor sec08H
    fun_prop
  have hcyl : Measurable (fun p : Sec07CylModel => ENNReal.ofReal (cylDensity p)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold cylDensity
    fun_prop
  rw [perelmanWeightedMeasure, pMet_volume, cylMeasure]
  rw [← withDensity_mul
    (μ := riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) cylMetric)
    (f := fun p : Sec07CylModel => ENNReal.ofReal (Real.exp (a * sec08H p.2)))
    (g := fun p : Sec07CylModel => ENNReal.ofReal (perelmanDensity 3 1
      (fun q : Sec07CylModel => c + q.2 ^ 2 / 4 + a * sec08H q.2) p))
    hvol hper]
  rw [show ((fun p : Sec07CylModel => ENNReal.ofReal (Real.exp (a * sec08H p.2))) *
        fun p : Sec07CylModel =>
          ENNReal.ofReal (perelmanDensity 3 1
            (fun q : Sec07CylModel => c + q.2 ^ 2 / 4 + a * sec08H q.2) p)) =
      fun p : Sec07CylModel => ENNReal.ofReal (2 * Real.exp (-c) * cylDensity p) by
    funext p
    exact pMet_perelmanDensity_mul a c p]
  rw [show (fun p : Sec07CylModel => ENNReal.ofReal (2 * Real.exp (-c) * cylDensity p)) =
      ((fun _ : Sec07CylModel => ENNReal.ofReal (2 * Real.exp (-c))) *
        fun p : Sec07CylModel => ENNReal.ofReal (cylDensity p)) by
    funext p
    rw [Pi.mul_apply, ENNReal.ofReal_mul
      (mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos _)))]]
  rw [withDensity_mul _ measurable_const hcyl, withDensity_const,
    withDensity_smul_measure]
lemma modelMass_pMet (a c : ℝ) :
    modelMass (pMet a) (fun p : Sec07CylModel => c + p.2 ^ 2 / 4 + a * sec08H p.2) =
      modelMass cylMetric (cylPotential c) := by
  unfold modelMass
  rw [pMet_volume]
  rw [show (fun p : Sec07CylModel => ENNReal.ofReal (Real.exp (a * sec08H p.2))) =
      fun p => ((Real.exp (a * sec08H p.2)).toNNReal : ENNReal) by
    funext p
    rw [ENNReal.ofReal_eq_coe_nnreal (le_of_lt (Real.exp_pos _)),
      Real.toNNReal_of_nonneg (le_of_lt (Real.exp_pos _))]]
  have hmeas : @Measurable Sec07CylModel NNReal
      DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
      NNReal.measurableSpace
      (fun p => (Real.exp (a * sec08H p.2)).toNNReal) := by
    have hcont : Continuous fun p : Sec07CylModel => Real.exp (a * sec08H p.2) := by
      unfold sec08H
      fun_prop
    have hm : @Measurable Sec07CylModel ℝ
        DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
        Real.measurableSpace (fun p : Sec07CylModel => Real.exp (a * sec08H p.2)) :=
      @Continuous.measurable Sec07CylModel ℝ _ _
        sec08CloseCylOpensMeasurable _ Real.measurableSpace _ _ hcont
    exact hm.real_toNNReal
  rw [@integral_withDensity_eq_integral_smul Sec07CylModel ℝ
    DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
    (riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) cylMetric)
    _ _ (fun p : Sec07CylModel => (Real.exp (a * sec08H p.2)).toNNReal) hmeas
    (fun p => Real.exp (-(c + p.2 ^ 2 / 4 + a * sec08H p.2)))]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  rw [NNReal.smul_def, Real.coe_toNNReal _ (le_of_lt (Real.exp_pos _))]
  rw [smul_eq_mul]
  rw [← Real.exp_add]
  congr 1
  rw [cylPotential_apply]
  ring


lemma modelMass_cylPotential (c : ℝ) :
    modelMass cylMetric (cylPotential c) = 2 * Real.exp (-c) := by
  unfold modelMass
  rw [show (fun p : Sec07CylModel => Real.exp (-(cylPotential c p))) =
      fun p => Real.exp (-c) * Real.exp (-(cylPotential 0 p)) by
    funext p
    rw [cylPotential_apply, cylPotential_apply]
    rw [show -(c + p.2 ^ 2 / 4) = -c + -(0 + p.2 ^ 2 / 4) by ring,
      Real.exp_add]]
  rw [integral_const_mul]
  have h2 : (4 * Real.pi) ^ (-(3 / 2 : ℝ)) *
      (∫ p : Sec07CylModel, Real.exp (-(cylPotential 0 p))
        ∂riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) cylMetric) = 2 := by
    simpa [modelMass] using modelMass_cylPotential_zero
  calc (4 * Real.pi) ^ (-(3 / 2 : ℝ)) *
        (Real.exp (-c) *
          ∫ p : Sec07CylModel, Real.exp (-(cylPotential 0 p))
            ∂riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) cylMetric) =
      Real.exp (-c) * ((4 * Real.pi) ^ (-(3 / 2 : ℝ)) *
        ∫ p : Sec07CylModel, Real.exp (-(cylPotential 0 p))
          ∂riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) cylMetric) := by ring
    _ = Real.exp (-c) * 2 := by rw [h2]
    _ = 2 * Real.exp (-c) := by ring

lemma two_exp_neg_c (Gq : CylDeckGroup.{u}) :
    2 * Real.exp (-Gq.c) = (Nat.card Gq.Γ : ℝ) := by
  have hd : (0 : ℝ) < (Nat.card Gq.Γ : ℝ) := by
    exact_mod_cast Nat.card_pos (α := Gq.Γ)
  rw [CylDeckGroup.c, neg_sub, Real.exp_sub,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hd]
  field_simp [hd.ne']

lemma modelMass_pMet_card (Gq : CylDeckGroup.{u}) (a : ℝ) :
    modelMass (pMet a) (fun p : Sec07CylModel => Gq.c + p.2 ^ 2 / 4 + a * sec08H p.2) =
      (Nat.card Gq.Γ : ℝ) := by
  rw [modelMass_pMet, modelMass_cylPotential, two_exp_neg_c]

lemma modelMassQuot_pMet (Gq : CylDeckGroup.{u}) (a : ℝ) :
    modelMassQuot Gq (pMet a)
      (fun p : Sec07CylModel => Gq.c + p.2 ^ 2 / 4 + a * sec08H p.2) = 1 := by
  unfold modelMassQuot
  rw [modelMass_pMet_card]
  have hd : (Nat.card Gq.Γ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Gq.Γ)).ne'
  field_simp [hd]

/-- The explicit `W`-bracket along the warped model path, after substituting the exact
scalar curvature and gradient norm. -/
noncomputable def sec08WBracket (a c : ℝ) (p : Sec07CylModel) : ℝ :=
  c - 3 - 4 * a + a * sec08H p.2 + Real.exp (-(a * sec08H p.2)) +
    p.2 ^ 2 * (1 / 2 + 2 * a - 2 * a ^ 2)

lemma pMet_wBracket (a c : ℝ) (p : Sec07CylModel) :
    wEntropyBracket 3 1
        (metricScalarAt (I := CylModelI) (M := Sec07CylModel) (pMet a))
        (normGradSqFun (I := CylModelI) (M := Sec07CylModel) (pMet a)
          (fun q : Sec07CylModel => c + q.2 ^ 2 / 4 + a * sec08H q.2))
        (fun q : Sec07CylModel => c + q.2 ^ 2 / 4 + a * sec08H q.2) p =
      sec08WBracket a c p := by
  unfold wEntropyBracket sec08WBracket
  rw [pMet_scalar, pMet_normGradSq_potential]
  ring

lemma integral_sec08WBracket (a c : ℝ) (ha : -(1 / 4 : ℝ) < a) :
    (∫ p : Sec07CylModel, sec08WBracket a c p ∂cylMeasure) = modelPathWQuot c a := by
  have hH : Integrable (fun p : Sec07CylModel => a * sec08H p.2) cylMeasure := by
    have h1 : Integrable (fun p : Sec07CylModel => p.2 ^ 2) cylMeasure :=
      integrable_cylMeasure_x_sq
    have h2 : Integrable (fun p : Sec07CylModel => (2 : ℝ)) cylMeasure := integrable_const 2
    exact (h1.sub h2).const_mul a
  have hexp : Integrable (fun p : Sec07CylModel =>
      Real.exp (-(a * sec08H p.2))) cylMeasure := sec08IntegrableExpNegH ha
  have hx2 : Integrable (fun p : Sec07CylModel =>
      p.2 ^ 2 * (1 / 2 + 2 * a - 2 * a ^ 2)) cylMeasure :=
    (integrable_cylMeasure_x_sq).mul_const _
  have hconst : Integrable (fun _ : Sec07CylModel => c - 3 - 4 * a) cylMeasure :=
    integrable_const _
  unfold sec08WBracket
  rw [integral_add
    (f := fun p : Sec07CylModel =>
      (c - 3 - 4 * a + a * sec08H p.2) + Real.exp (-(a * sec08H p.2)))
    (g := fun p : Sec07CylModel => p.2 ^ 2 * (1 / 2 + 2 * a - 2 * a ^ 2))
    ((hconst.add hH).add hexp) hx2]
  rw [integral_add (f := fun p : Sec07CylModel => c - 3 - 4 * a + a * sec08H p.2)
    (g := fun p : Sec07CylModel => Real.exp (-(a * sec08H p.2)))
    (hconst.add hH) hexp]
  rw [integral_add (f := fun _ : Sec07CylModel => c - 3 - 4 * a)
    (g := fun p : Sec07CylModel => a * sec08H p.2) hconst hH]
  have hc : (∫ _p : Sec07CylModel, (c - 3 - 4 * a) ∂cylMeasure) = c - 3 - 4 * a := by
    rw [show (∫ _p : Sec07CylModel, (c - 3 - 4 * a) ∂cylMeasure) =
        (c - 3 - 4 * a) * ∫ _p : Sec07CylModel, (1 : ℝ) ∂cylMeasure by
      rw [← integral_const_mul]
      congr 1
      funext p
      ring]
    rw [integral_cylMeasure_one]
    ring
  have hHa : (∫ p : Sec07CylModel, a * sec08H p.2 ∂cylMeasure) = 0 := by
    rw [integral_const_mul]
    have h : (∫ p : Sec07CylModel, sec08H p.2 ∂cylMeasure) = 0 := by
      simpa only [modelH_eq_sec08H] using integral_cylMeasure_modelH
    rw [h, mul_zero]
  have he : (∫ p : Sec07CylModel, Real.exp (-(a * sec08H p.2)) ∂cylMeasure) =
      Real.exp (2 * a) / Real.sqrt (1 + 4 * a) := by
    rw [← modelPathMass, modelPathMass_eq ha]
  have hx : (∫ p : Sec07CylModel,
      p.2 ^ 2 * (1 / 2 + 2 * a - 2 * a ^ 2) ∂cylMeasure) =
      2 * (1 / 2 + 2 * a - 2 * a ^ 2) := by
    rw [show (∫ p : Sec07CylModel,
        p.2 ^ 2 * (1 / 2 + 2 * a - 2 * a ^ 2) ∂cylMeasure) =
        (1 / 2 + 2 * a - 2 * a ^ 2) *
          ∫ p : Sec07CylModel, p.2 ^ 2 ∂cylMeasure by
      rw [← integral_const_mul]
      congr 1
      funext p
      ring]
    rw [integral_cylMeasure_x_sq]
    ring
  rw [hc, hHa, he, hx]
  unfold modelPathWQuot
  rw [modelPathJ_eq ha]
  ring

lemma modelW_pMet (a c : ℝ) (ha : -(1 / 4 : ℝ) < a) :
    modelW (pMet a)
        (fun p : Sec07CylModel => c + p.2 ^ 2 / 4 + a * sec08H p.2) =
      2 * Real.exp (-c) * modelPathWQuot c a := by
  unfold modelW
  rw [DifferentialGeometry.RicciFlow.bamlerWFunctional_eq_bamler_integral]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  rw [hdim]
  have hbracket : ∀ p : Sec07CylModel,
      1 * ((pMet a).inner p
        (gradientFun (I := CylModelI) (M := Sec07CylModel) (pMet a)
          (fun q : Sec07CylModel => c + q.2 ^ 2 / 4 + a * sec08H q.2) p)
        (gradientFun (I := CylModelI) (M := Sec07CylModel) (pMet a)
          (fun q : Sec07CylModel => c + q.2 ^ 2 / 4 + a * sec08H q.2) p) +
        metricScalarAt (I := CylModelI) (M := Sec07CylModel) (pMet a) p) +
        (c + p.2 ^ 2 / 4 + a * sec08H p.2) - ((3 : ℕ) : ℝ) =
      sec08WBracket a c p := by
    intro p
    unfold sec08WBracket
    rw [show ((pMet a).inner p
        (gradientFun (I := CylModelI) (M := Sec07CylModel) (pMet a)
          (fun q : Sec07CylModel => c + q.2 ^ 2 / 4 + a * sec08H q.2) p)
        (gradientFun (I := CylModelI) (M := Sec07CylModel) (pMet a)
          (fun q : Sec07CylModel => c + q.2 ^ 2 / 4 + a * sec08H q.2) p)) =
        normGradSqFun (I := CylModelI) (M := Sec07CylModel) (pMet a)
          (fun q : Sec07CylModel => c + q.2 ^ 2 / 4 + a * sec08H q.2) p by
      rw [normGradSqFun_def, DifferentialGeometry.Geometry.Connection.gradient_eq_gradFun]]
    rw [pMet_scalar, pMet_normGradSq_potential]
    ring
  rw [show (∫ p : Sec07CylModel,
        1 * ((pMet a).inner p
          (gradientFun (I := CylModelI) (M := Sec07CylModel) (pMet a)
            (fun q : Sec07CylModel => c + q.2 ^ 2 / 4 + a * sec08H q.2) p)
          (gradientFun (I := CylModelI) (M := Sec07CylModel) (pMet a)
            (fun q : Sec07CylModel => c + q.2 ^ 2 / 4 + a * sec08H q.2) p) +
          metricScalarAt (I := CylModelI) (M := Sec07CylModel) (pMet a) p) +
          (c + p.2 ^ 2 / 4 + a * sec08H p.2) - ((3 : ℕ) : ℝ)
        ∂perelmanWeightedMeasure
          (riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) (pMet a))
          3 1 (fun p : Sec07CylModel => c + p.2 ^ 2 / 4 + a * sec08H p.2)) =
      ∫ p : Sec07CylModel, sec08WBracket a c p
        ∂perelmanWeightedMeasure
          (riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) (pMet a))
          3 1 (fun p : Sec07CylModel => c + p.2 ^ 2 / 4 + a * sec08H p.2) by
    congr 1
    funext p
    exact hbracket p]
  rw [perelman_pMet_potential, integral_smul_measure, smul_eq_mul]
  rw [integral_sec08WBracket a c ha]
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos _)))]

/-- The quotient-normalized `W` of the warped model path equals the one-dimensional
exact model functional `modelPathWQuot`. -/
theorem modelWQuot_pMet (Gq : CylDeckGroup.{u}) (a : ℝ)
    (ha : -(1 / 4 : ℝ) < a) :
    modelWQuot Gq (pMet a)
        (fun p : Sec07CylModel => Gq.c + p.2 ^ 2 / 4 + a * sec08H p.2) =
      modelPathWQuot Gq.c a := by
  unfold modelWQuot
  rw [modelW_pMet a Gq.c ha, two_exp_neg_c Gq]
  have hd : (Nat.card Gq.Γ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Gq.Γ)).ne'
  field_simp [hd]

/-- Exact cubic Taylor expansion of the quotient-normalized `W` along the warped
model path, with the paper's cubic coefficient `32/3`. -/
theorem modelWQuot_pMet_cubicTaylor (Gq : CylDeckGroup.{u}) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, |a| ≤ 1 / 8 →
      |modelWQuot Gq (pMet a)
          (fun p : Sec07CylModel => Gq.c + p.2 ^ 2 / 4 + a * sec08H p.2) -
          Gq.theta + (32 / 3) * a ^ 3| ≤ C * |a| ^ 4 := by
  obtain ⟨C, hC, hb⟩ := modelPathWQuot_cubicTaylor_remainder Gq.c
  refine ⟨C, hC, ?_⟩
  intro a ha
  have ha' : -(1 / 4 : ℝ) < a := by
    have := (abs_le.mp ha).1
    linarith
  rw [modelWQuot_pMet Gq a ha']
  have h := hb a ha
  have htheta : Gq.theta = Gq.c - 1 := rfl
  rw [htheta]
  convert h using 2

/-- The fixed cubic Taylor inequality holds exactly on the quotient-normalized warped model
path, with `V = 1` and the paper's `32/3` cubic coefficient. -/
theorem cubicTaylorFixed_model_path (Gq : CylDeckGroup.{u}) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, |a| ≤ 1 / 8 →
      |Gq.theta - modelWQuot Gq (pMet a)
          (fun p : Sec07CylModel => Gq.c + p.2 ^ 2 / 4 + a * sec08H p.2) -
          (32 / 3) * a ^ 3| ≤ C * |a| ^ 4 := by
  obtain ⟨C, hC, hb⟩ := modelWQuot_pMet_cubicTaylor Gq
  refine ⟨C, hC, ?_⟩
  intro a ha
  have h := hb a ha
  rw [show Gq.theta - modelWQuot Gq (pMet a)
        (fun p : Sec07CylModel => Gq.c + p.2 ^ 2 / 4 + a * sec08H p.2) -
        (32 / 3) * a ^ 3 =
      -(modelWQuot Gq (pMet a)
        (fun p : Sec07CylModel => Gq.c + p.2 ^ 2 / 4 + a * sec08H p.2) -
        Gq.theta + (32 / 3) * a ^ 3) by ring, abs_neg]
  exact h

set_option backward.isDefEq.respectTransparency true


/-! ## General axial warped-product `J`-identity and cutoff `lem:cubic-taylor` -/

/-- Axial cylinder metric `g_A = dx^2 + e^{A(x)} g_S` via warp factor `e^{A(x)/2}`. -/
noncomputable def axialWarp (A : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (A x / 2)

lemma axialWarp_cd (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (axialWarp A) := by
  unfold axialWarp
  exact (hA.div_const 2).exp

lemma axialWarp_pos (A : ℝ → ℝ) (x : ℝ) : 0 < axialWarp A x := by
  unfold axialWarp
  exact Real.exp_pos _

lemma axialWarp_sq (A : ℝ → ℝ) (x : ℝ) : axialWarp A x ^ 2 = Real.exp (A x) := by
  unfold axialWarp
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

lemma axialWarp_deriv (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (x : ℝ) :
    deriv (axialWarp A) x = (deriv A x / 2) * axialWarp A x := by
  have hd : HasDerivAt A (deriv A x) x :=
    ((hA.differentiable (by simp)) x).hasDerivAt
  have hdiv : HasDerivAt (fun t : ℝ => A t / 2) (deriv A x / 2) x := hd.div_const 2
  rw [show axialWarp A = fun t : ℝ => Real.exp (A t / 2) from rfl, hdiv.exp.deriv]
  ring

lemma axialWarp_deriv2 (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (x : ℝ) :
    deriv (deriv (axialWarp A)) x =
      (deriv (deriv A) x / 2 + deriv A x ^ 2 / 4) * axialWarp A x := by
  have hfn : deriv (axialWarp A) = fun t : ℝ => (deriv A t / 2) * axialWarp A t := by
    funext t
    exact axialWarp_deriv A hA t
  rw [hfn]
  have hdA : ContDiff ℝ ∞ (deriv A) := (contDiff_infty_iff_deriv.mp hA).2
  have hd2 : HasDerivAt (deriv A) (deriv (deriv A) x) x :=
    ((hdA.differentiable (by simp)) x).hasDerivAt
  have hd1 : HasDerivAt (fun t : ℝ => deriv A t / 2) (deriv (deriv A) x / 2) x :=
    hd2.div_const 2
  have hdw : HasDerivAt (axialWarp A) ((deriv A x / 2) * axialWarp A x) x := by
    have := ((axialWarp_cd A hA).differentiable (by simp) x).hasDerivAt
    rwa [axialWarp_deriv A hA x] at this
  rw [show (fun t : ℝ => deriv A t / 2 * axialWarp A t) =
      (fun t : ℝ => deriv A t / 2) * axialWarp A from rfl, (hd1.mul hdw).deriv]
  ring

/-- The smooth warped-cylinder metric `g_A = dx^2 + e^{A(x)} g_{S^2}`. -/
noncomputable def axialMet (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) :
    SmoothRiemannianMetric CylModelI Sec07CylModel :=
  warpedCylinderMetric (axialWarp A) (axialWarp_cd A hA) (axialWarp_pos A)

/-- The radial perturbed potential `f_{c,A,q} = c + x^2 / 4 + A(x) + q(x)`. -/
noncomputable def axialPot (c : ℝ) (A q : ℝ → ℝ) (p : Sec07CylModel) : ℝ :=
  c + p.2 ^ 2 / 4 + A p.2 + q p.2

lemma axialMet_inner (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (p : Sec07CylModel)
    (v w : TangentSpace CylModelI p) :
    (axialMet A hA).inner p v w =
      v.2 * w.2 + axialWarp A p.2 ^ 2 * cylinderSphereMetric.inner p.1 v.1 w.1 := by
  rcases p with ⟨y, x⟩
  rw [axialMet, warpedCylinderMetric, Diffeomorph.pullbackMetricCross_inner]
  change (warpedCylinderBaseMetric (axialWarp A) (axialWarp_cd A hA)
      (axialWarp_pos A)).inner (x, y)
      (mfderiv WarpedCylinderModel WarpedCylinderBaseModel
        (Prod.swap : WarpedCylinder → WarpedCylinderBase) (y, x) v)
      (mfderiv WarpedCylinderModel WarpedCylinderBaseModel
        (Prod.swap : WarpedCylinder → WarpedCylinderBase) (y, x) w) =
    v.2 * w.2 + axialWarp A x ^ 2 * cylinderSphereMetric.inner y v.1 w.1
  rw [mfderiv_swap_warpedCylinder_apply, mfderiv_swap_warpedCylinder_apply]
  exact warpedCylinderBase_inner_pair (axialWarp A) (axialWarp_cd A hA)
    (axialWarp_pos A) x y v.2 w.2 v.1 w.1

lemma axialMet_scalar (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (p : Sec07CylModel) :
    metricScalarAt (I := CylModelI) (M := Sec07CylModel) (axialMet A hA) p =
      Real.exp (-A p.2) - 2 * deriv (deriv A) p.2 - (3 / 2 : ℝ) * deriv A p.2 ^ 2 := by
  rw [axialMet, DifferentialGeometry.Geometry.Curvature.metricScalarAt_warpedCylinderMetric]
  have hpos : 0 < axialWarp A p.2 := axialWarp_pos A p.2
  have hne : axialWarp A p.2 ≠ 0 := ne_of_gt hpos
  rw [axialWarp_deriv2 A hA p.2, axialWarp_deriv A hA p.2, axialWarp_sq]
  have hexp : Real.exp (A p.2) ≠ 0 := Real.exp_ne_zero _
  rw [show Real.exp (-A p.2) = (Real.exp (A p.2))⁻¹ by rw [Real.exp_neg]]
  field_simp [hne, hexp]
  ring

lemma axialMet_axis_unit (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (p : Sec07CylModel) :
    (axialMet A hA).inner p (cylinderAxis p) (cylinderAxis p) = 1 := by
  have haxis : cylinderAxis p =
      (show TangentSpace CylModelI p from ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) := rfl
  rw [haxis, axialMet_inner]
  change 1 * 1 + axialWarp A p.2 ^ 2 *
      (cylinderSphereMetric.inner p.1 (0 : TangentSpace (𝓡 2) p.1)
        (0 : TangentSpace (𝓡 2) p.1)) = 1
  simp

lemma axialMet_gradFun_height (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (p : Sec07CylModel) :
    gradFun (I := CylModelI) (M := Sec07CylModel) (axialMet A hA) Prod.snd p =
      cylinderAxis p := by
  exact DifferentialGeometry.Geometry.Metric.WarpedProduct.gradFun_height
    (h := cylinderSphereMetric) (G := axialMet A hA) (fun x : ℝ => axialWarp A x ^ 2)
    (fun q v w => axialMet_inner A hA q v w) p

lemma axialMet_normGradSq_radial (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (p : Sec07CylModel) :
    normGradSqFun (I := CylModelI) (M := Sec07CylModel) (axialMet A hA)
      (fun q : Sec07CylModel => φ q.2) p = deriv φ p.2 ^ 2 := by
  rw [normGradSqFun_def]
  rw [DifferentialGeometry.Geometry.Operator.gradFun_comp (axialMet A hA)
    ((hφ.differentiable (by simp)) p.2) mdifferentiableAt_snd]
  rw [axialMet_gradFun_height]
  rw [((axialMet A hA).inner p).map_smul (deriv φ p.2) (cylinderAxis p), smul_apply,
    ((axialMet A hA).inner p (cylinderAxis p)).map_smul (deriv φ p.2) (cylinderAxis p),
    axialMet_axis_unit]
  simp only [smul_eq_mul, mul_one, pow_two]

lemma axialMet_normGradSq_potential (c : ℝ) (A q : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hq : ContDiff ℝ ∞ q) (p : Sec07CylModel) :
    normGradSqFun (I := CylModelI) (M := Sec07CylModel) (axialMet A hA)
      (axialPot c A q) p = (p.2 / 2 + deriv A p.2 + deriv q p.2) ^ 2 := by
  let φ : ℝ → ℝ := fun x => c + x ^ 2 / 4 + A x + q x
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  have hfun : axialPot c A q = fun q' : Sec07CylModel => φ q'.2 := by
    funext q'
    rfl
  rw [hfun, axialMet_normGradSq_radial A hA φ hφ p]
  have hd : deriv φ p.2 = p.2 / 2 + deriv A p.2 + deriv q p.2 := by
    have h1 : HasDerivAt (fun x : ℝ => c + x ^ 2 / 4) (p.2 / 2) p.2 := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * p.2) p.2 := by
        simpa using (hasDerivAt_pow (𝕜 := ℝ) 2 p.2)
      convert (hsq.div_const 4).const_add c using 1
      ring
    have h2 : HasDerivAt A (deriv A p.2) p.2 :=
      ((hA.differentiable (by simp)) p.2).hasDerivAt
    have h3 : HasDerivAt q (deriv q p.2) p.2 :=
      ((hq.differentiable (by simp)) p.2).hasDerivAt
    exact ((h1.add h2).add h3).deriv
  rw [hd]

lemma axialMet_zero_eq_pMet_zero :
    axialMet (fun _ => 0) contDiff_const = pMet 0 := by
  have hw : axialWarp (fun _ => 0) = pWarp 0 := by
    funext x
    unfold axialWarp pWarp sec08H
    ring_nf
  unfold axialMet pMet
  simp_rw [hw]

lemma axialMet_density (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (p : Sec07CylModel) :
    riemannianVolumeDensity cylMetric (axialMet A hA) p = Real.exp (A p.2) := by
  rw [← pMet_zero_eq_cylMetric, ← axialMet_zero_eq_pMet_zero]
  rw [riemannianVolumeDensity_apply_of_mem_chart_source _ _ p (mem_chart_source _ p)]
  let w : ℝ := axialWarp A p.2
  let L : TangentSpace CylModelI p →ₗ[ℝ] TangentSpace CylModelI p :=
    (w • (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))).prodMap
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have hdet : L.det = w ^ 2 := by
    change LinearMap.det ((w • (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2))).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = w ^ 2
    rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
    norm_num [Module.finrank_fin_fun]
  have hL : ∀ v w' : TangentSpace CylModelI p,
      (axialMet A hA).inner p v w' =
        (axialMet (fun _ => 0) contDiff_const).inner p (L v) (L w') := by
    intro v w'
    rw [axialMet_inner, axialMet_inner]
    rw [show v = (v.1, v.2) from rfl, show w' = (w'.1, w'.2) from rfl]
    have hv : L (v.1, v.2) = (w • v.1, v.2) := rfl
    have hw' : L (w'.1, w'.2) = (w • w'.1, w'.2) := rfl
    rw [hv, hw']
    have hw0 : axialWarp (fun _ => 0) p.2 = 1 := by
      unfold axialWarp
      simp
    dsimp only
    rw [hw0, one_pow, one_mul]
    let v1 : TangentSpace (𝓡 2) p.1 := v.1
    let w1 : TangentSpace (𝓡 2) p.1 := w'.1
    change v.2 * w'.2 + w ^ 2 * (cylinderSphereMetric.inner p.1 v1 w1) =
      v.2 * w'.2 + (cylinderSphereMetric.inner p.1 (w • v1) (w • w1))
    rw [(cylinderSphereMetric.inner p.1 (w • v1)).map_smul w w1,
      (cylinderSphereMetric.inner p.1).map_smul w v1,
      smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hratio := chartDensity_eq_abs_det_mul_of_inner_eq
    (axialMet (fun _ => 0) contDiff_const) (axialMet A hA) p p (mem_chart_source _ p) L hL
  rw [hratio]
  have hwpos : 0 ≤ w := (axialWarp_pos A p.2).le
  rw [hdet, abs_of_nonneg (sq_nonneg w)]
  have hc : chartDensity (axialMet (fun _ => 0) contDiff_const) p p ≠ 0 :=
    ne_of_gt (chartDensity_pos _ _ (mem_chart_source _ p))
  field_simp [hc]
  unfold w axialWarp
  rw [← Real.exp_nat_mul]
  congr 1
  ring

lemma axialMet_volume (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) :
    riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) (axialMet A hA) =
      (riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) cylMetric).withDensity
        (fun p => ENNReal.ofReal (Real.exp (A p.2))) := by
  rw [riemannianVolumeMeasure_eq_withDensity cylMetric (axialMet A hA)]
  congr 1
  funext p
  rw [axialMet_density]

lemma axialMet_perelmanDensity_mul (c : ℝ) (A q : ℝ → ℝ) (p : Sec07CylModel) :
    ENNReal.ofReal (Real.exp (A p.2)) *
        ENNReal.ofReal (perelmanDensity 3 1 (axialPot c A q) p) =
      ENNReal.ofReal (2 * Real.exp (-c) * Real.exp (-q p.2) * cylDensity p) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have hd := perelmanDensity_cylPotential_zero p
  unfold perelmanDensity at hd ⊢
  have hd' : perelmanDensityPrefactor 3 1 * Real.exp (-(0 + p.2 ^ 2 / 4)) =
      2 * cylDensity p := by
    simpa [cylPotential] using hd
  have hexp : Real.exp (A p.2) * Real.exp (-(axialPot c A q p)) =
      Real.exp (-c) * Real.exp (-q p.2) * Real.exp (-(0 + p.2 ^ 2 / 4)) := by
    unfold axialPot
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc Real.exp (A p.2) * (perelmanDensityPrefactor 3 1 * Real.exp (-(axialPot c A q p)))
      = perelmanDensityPrefactor 3 1 * (Real.exp (A p.2) * Real.exp (-(axialPot c A q p))) := by
          ring
    _ = perelmanDensityPrefactor 3 1 *
          (Real.exp (-c) * Real.exp (-q p.2) * Real.exp (-(0 + p.2 ^ 2 / 4))) := by
          rw [hexp]
    _ = Real.exp (-c) * Real.exp (-q p.2) *
          (perelmanDensityPrefactor 3 1 * Real.exp (-(0 + p.2 ^ 2 / 4))) := by ring
    _ = Real.exp (-c) * Real.exp (-q p.2) * (2 * cylDensity p) := by rw [hd']
    _ = 2 * Real.exp (-c) * Real.exp (-q p.2) * cylDensity p := by ring

lemma perelman_axialMet_potential (c : ℝ) (A q : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hq : ContDiff ℝ ∞ q) :
    perelmanWeightedMeasure
        (riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) (axialMet A hA))
        3 1 (axialPot c A q) =
      (ENNReal.ofReal (2 * Real.exp (-c)) • cylMeasure).withDensity
        (fun p => ENNReal.ofReal (Real.exp (-q p.2))) := by
  have hvol : Measurable (fun p : Sec07CylModel => ENNReal.ofReal (Real.exp (A p.2))) := by
    apply ENNReal.measurable_ofReal.comp
    exact (Real.continuous_exp.comp (hA.continuous.comp continuous_snd)).measurable
  have hper : Measurable (fun p : Sec07CylModel =>
      ENNReal.ofReal (perelmanDensity 3 1 (axialPot c A q) p)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold perelmanDensity perelmanDensityPrefactor axialPot
    have hAc : Continuous A := hA.continuous
    have hqc : Continuous q := hq.continuous
    fun_prop
  have hcyl : Measurable (fun p : Sec07CylModel => ENNReal.ofReal (cylDensity p)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold cylDensity
    fun_prop
  have hqmeas : Measurable (fun p : Sec07CylModel => ENNReal.ofReal (Real.exp (-q p.2))) := by
    apply ENNReal.measurable_ofReal.comp
    exact (Real.continuous_exp.comp (hq.continuous.comp continuous_snd).neg).measurable
  rw [perelmanWeightedMeasure, axialMet_volume, cylMeasure]
  rw [← withDensity_mul
    (μ := riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) cylMetric)
    (f := fun p : Sec07CylModel => ENNReal.ofReal (Real.exp (A p.2)))
    (g := fun p : Sec07CylModel => ENNReal.ofReal (perelmanDensity 3 1 (axialPot c A q) p))
    hvol hper]
  have hprod : ((fun p : Sec07CylModel => ENNReal.ofReal (Real.exp (A p.2))) *
        fun p : Sec07CylModel => ENNReal.ofReal (perelmanDensity 3 1 (axialPot c A q) p)) =
      (fun p : Sec07CylModel =>
        ENNReal.ofReal (2 * Real.exp (-c) * Real.exp (-q p.2)) *
          ENNReal.ofReal (cylDensity p)) := by
    funext p
    rw [Pi.mul_apply, axialMet_perelmanDensity_mul,
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        (Real.exp_pos _).le)]
  rw [hprod]
  have hcmeas : Measurable (fun p : Sec07CylModel =>
      ENNReal.ofReal (2 * Real.exp (-c) * Real.exp (-q p.2))) := by
    apply ENNReal.measurable_ofReal.comp
    exact ((Real.continuous_exp.comp
      (hq.continuous.comp continuous_snd).neg).const_mul (2 * Real.exp (-c))).measurable
  rw [show (fun p : Sec07CylModel =>
        ENNReal.ofReal (2 * Real.exp (-c) * Real.exp (-q p.2)) * ENNReal.ofReal (cylDensity p)) =
      (fun p : Sec07CylModel => ENNReal.ofReal (2 * Real.exp (-c) * Real.exp (-q p.2))) *
        (fun p : Sec07CylModel => ENNReal.ofReal (cylDensity p)) from rfl]
  rw [withDensity_mul _ hcmeas hcyl]
  have hsplit : (fun p : Sec07CylModel => ENNReal.ofReal (2 * Real.exp (-c) * Real.exp (-q p.2))) =
      (fun _ : Sec07CylModel => ENNReal.ofReal (2 * Real.exp (-c))) *
        (fun p : Sec07CylModel => ENNReal.ofReal (Real.exp (-q p.2))) := by
    funext p
    rw [Pi.mul_apply, ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.exp_pos _).le)]
  have hswap : Measure.withDensity
        (Measure.withDensity
          (riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) cylMetric)
          (fun p => ENNReal.ofReal (2 * Real.exp (-c) * Real.exp (-q p.2))))
        (fun p => ENNReal.ofReal (cylDensity p)) =
      Measure.withDensity
        (Measure.withDensity
          (Measure.withDensity
            (riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) cylMetric)
            (fun p => ENNReal.ofReal (cylDensity p)))
          (fun _ => ENNReal.ofReal (2 * Real.exp (-c))))
        (fun p => ENNReal.ofReal (Real.exp (-q p.2))) := by
    rw [← withDensity_mul _ hcmeas hcyl, ← withDensity_mul _ hcyl measurable_const,
      ← withDensity_mul _ (Measurable.mul hcyl measurable_const) hqmeas]
    congr 1
    funext p
    have hcd : 0 ≤ cylDensity p := by unfold cylDensity; positivity
    have hc2 : 0 ≤ 2 * Real.exp (-c) := mul_nonneg (by norm_num) (Real.exp_pos _).le
    simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (mul_nonneg hc2 (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul hcd, ← ENNReal.ofReal_mul (mul_nonneg hcd hc2)]
    congr 1
    ring
  rw [hswap, withDensity_const]

/-- A compactly supported continuous function on `ℝ` is bounded. -/
private lemma sec08_bounded_of_compactSupp {g : ℝ → ℝ} (hg : Continuous g) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x : ℝ, R ≤ |x| → g x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |g x| ≤ B := by
  have hcomp : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  have hne : (Set.Icc (-R) R).Nonempty := ⟨0, ⟨by linarith, hR.le⟩⟩
  obtain ⟨m, _, hm⟩ := hcomp.exists_isMaxOn hne (hg.abs.continuousOn)
  refine ⟨max |g m| 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : |x| ≤ R
  · have hmem : x ∈ Set.Icc (-R) R := abs_le.mp hx
    exact le_trans (hm hmem) (le_max_left _ _)
  · push Not at hx
    rw [hsupp x hx.le, abs_zero]
    exact le_max_right _ _

/-- `∫ x, rfGaussianDensity x = 1`. -/
private lemma sec08_integral_rfGaussianDensity :
    (∫ x : ℝ, DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity x) = 1 := by
  have h1 : (∫ p : Sec07CylModel, (1 : ℝ) ∂cylMeasure) = 1 := by
    simpa using integral_cylMeasure_one
  have h2 : (∫ p : Sec07CylModel, Real.exp (-(0 * sec08H p.2)) ∂cylMeasure) = 1 := by
    simpa only [zero_mul, neg_zero, Real.exp_zero] using h1
  have hfm : Measurable (fun y : ℝ => Real.exp (-(0 * sec08H y))) := by
    unfold sec08H
    fun_prop
  have hf0 : ∀ y : ℝ, 0 ≤ Real.exp (-(0 * sec08H y)) := fun y => (Real.exp_pos _).le
  have hdens_int : Integrable (fun y : ℝ =>
      Real.exp (-(0 * sec08H y)) *
        DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) (volume : Measure ℝ) := by
    have hpt : (fun y : ℝ => Real.exp (-(0 * sec08H y)) *
          DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) =
        fun y : ℝ => (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
      funext y
      rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq, zero_mul, neg_zero,
        Real.exp_zero, one_mul]
    rw [hpt]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  have h3 := integral_cylMeasure_axial_nonneg (fun y => Real.exp (-(0 * sec08H y)))
    hfm hf0 hdens_int
  rw [h2, DifferentialGeometry.Analysis.Gaussian.integral_rfGaussian_eq_integral_density] at h3
  simpa only [zero_mul, neg_zero, Real.exp_zero, one_mul] using h3.symm

/-- Any bounded continuous axial function is `cylMeasure`-integrable with integral equal to the
1D Gaussian-weighted integral against `rfGaussianDensity`. -/
lemma sec08_cylMeasure_axial_bounded {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ} (_hB : 0 ≤ B)
    (hgB : ∀ x : ℝ, |g x| ≤ B) :
    Integrable (fun p : Sec07CylModel => g p.2) cylMeasure ∧
      (∫ p : Sec07CylModel, g p.2 ∂cylMeasure) =
        ∫ y : ℝ, g y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
  let M : ℝ := B + 1
  let f : ℝ → ℝ := fun y => g y + M
  have hf_meas : Measurable f := (hg.add continuous_const).measurable
  have hf_nn : ∀ y : ℝ, 0 ≤ f y := fun y => by
    have := (abs_le.mp (hgB y)).1
    dsimp only [f, M]
    linarith
  have hf_ge1 : ∀ y : ℝ, 1 ≤ f y := fun y => by
    have := (abs_le.mp (hgB y)).1
    dsimp only [f, M]
    linarith
  have hf_le : ∀ y : ℝ, f y ≤ 2 * B + 1 := fun y => by
    have := (abs_le.mp (hgB y)).2
    dsimp only [f, M]
    linarith
  have hdens_cont : Continuous DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity := by
    have hpt : DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity =
        fun y : ℝ => (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
      funext y
      rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]
    rw [hpt]
    fun_prop
  have hdens_int : Integrable DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity
      (volume : Measure ℝ) := by
    have hpt : DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity =
        fun y : ℝ => (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
      funext y
      rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]
    rw [hpt]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  have hdens_nn : ∀ y : ℝ, 0 ≤ DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
    intro y
    rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]
    positivity
  have hf_int1 : Integrable (fun y : ℝ => f y *
      DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) (volume : Measure ℝ) := by
    refine Integrable.mono' (hdens_int.const_mul (2 * B + 1)) ?_ ?_
    · exact (hf_meas.mul hdens_cont.measurable).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_nn y) (hdens_nn y))]
      exact mul_le_mul_of_nonneg_right (hf_le y) (hdens_nn y)
  let c : ℝ := ∫ y : ℝ, f y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y
  have hc_ge1 : 1 ≤ c := by
    calc (1 : ℝ) = ∫ y : ℝ, DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y :=
          sec08_integral_rfGaussianDensity.symm
      _ ≤ ∫ y : ℝ, f y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
          refine integral_mono hdens_int hf_int1 (fun y => ?_)
          have := mul_le_mul_of_nonneg_right (hf_ge1 y) (hdens_nn y)
          simpa only [one_mul] using this
  have hc_pos : 0 < c := by linarith
  have hint_f : (∫ p : Sec07CylModel, f p.2 ∂cylMeasure) = c := by
    rw [integral_cylMeasure_axial_nonneg f hf_meas hf_nn hf_int1]
    exact DifferentialGeometry.Analysis.Gaussian.integral_rfGaussian_eq_integral_density f
  have hf_cyl : Integrable (fun p : Sec07CylModel => f p.2) cylMeasure :=
    integrable_cylMeasure_of_nonneg_integral f hf_meas hf_nn hf_int1 hc_pos hint_f
  have hM_cyl : Integrable (fun _ : Sec07CylModel => M) cylMeasure := integrable_const M
  have hg_cyl : Integrable (fun p : Sec07CylModel => g p.2) cylMeasure := by
    have hfun : (fun p : Sec07CylModel => g p.2) = (fun p => f p.2) - (fun _ => M) := by
      funext p
      rw [Pi.sub_apply]
      dsimp only [f]
      ring
    rw [hfun]
    exact hf_cyl.sub hM_cyl
  refine ⟨hg_cyl, ?_⟩
  have hsub1 : (∫ p : Sec07CylModel, g p.2 ∂cylMeasure) =
      (∫ p : Sec07CylModel, f p.2 ∂cylMeasure) - (∫ _p : Sec07CylModel, M ∂cylMeasure) := by
    rw [← integral_sub hf_cyl hM_cyl]
    congr 1
    funext p
    dsimp only [f]
    ring
  have hM_eq : (∫ _p : Sec07CylModel, M ∂cylMeasure) = M := by
    rw [show (fun _ : Sec07CylModel => M) = fun p : Sec07CylModel => M * (1 : ℝ) by funext _; ring]
    rw [integral_const_mul, integral_cylMeasure_one, mul_one]
  have hsub2 : (∫ y : ℝ, g y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) =
      c - M := by
    have hM2 : (∫ y : ℝ, M * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) = M := by
      rw [integral_const_mul, sec08_integral_rfGaussianDensity, mul_one]
    have heq : (∫ y : ℝ, g y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) =
        ∫ y : ℝ, (f y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y -
          M * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) := by
      congr 1
      funext y
      dsimp only [f]
      ring
    rw [heq, integral_sub hf_int1 (hdens_int.const_mul M), hM2]
  linarith

/-- Any compactly supported `C^1` function on `ℝ` has zero derivative integral. -/
private lemma sec08_integral_deriv_eq_zero_of_compactSupp {F : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x : ℝ, R ≤ |x| → F x = 0) :
    Integrable (deriv F) (volume : Measure ℝ) ∧ (∫ x : ℝ, deriv F x) = 0 := by
  let R1 : ℝ := R + 1
  have hR1_pos : 0 < R1 := by positivity
  have hle : -R1 ≤ R1 := by linarith
  have hderiv_zero : ∀ x : ℝ, x ∉ Set.Ioc (-R1) R1 → deriv F x = 0 := by
    intro x hx
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    have hgt : R < |x| := by
      rcases hx with h1 | h2
      · have : x ≤ -(R + 1) := h1
        rw [abs_of_neg (by linarith)]
        linarith
      · have : R + 1 < x := h2
        rw [abs_of_pos (by linarith)]
        linarith
    have hnhds : F =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hgt)] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hy_ge : R ≤ |y| := by
        have := abs_sub_abs_le_abs_sub x y
        rw [abs_sub_comm x y] at this
        linarith
      exact hsupp y hy_ge
    rw [hnhds.deriv_eq]
    simp
  have hcont : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hint_ioc : IntegrableOn (deriv F) (Set.Ioc (-R1) R1) (volume : Measure ℝ) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint : Integrable (deriv F) (volume : Measure ℝ) :=
    (integrableOn_iff_integrable_of_support_subset (fun x hx => by
      by_contra hmem
      exact hx (hderiv_zero x hmem))).mp hint_ioc
  have hset_eq : (∫ x : ℝ, deriv F x) = ∫ x in Set.Ioc (-R1) R1, deriv F x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hderiv_zero).symm
  have hint_ab : IntervalIntegrable (deriv F) (volume : Measure ℝ) (-R1) R1 :=
    hcont.intervalIntegrable (-R1) R1
  have hftc : ∫ x in (-R1)..R1, deriv F x = F R1 - F (-R1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => ((hF.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)) x).hasDerivAt)
      hint_ab
  rw [intervalIntegral.integral_of_le hle] at hftc
  have hF_R1 : F R1 = 0 := hsupp R1 (by rw [abs_of_pos hR1_pos]; dsimp only [R1]; linarith)
  have hF_mR1 : F (-R1) = 0 :=
    hsupp (-R1) (by rw [abs_neg, abs_of_pos hR1_pos]; dsimp only [R1]; linarith)
  refine ⟨hint, ?_⟩
  linarith

/-- The `W`-bracket integrand for an axial warped metric `g_A` and axial potential `f_{c,A,q}`. -/
noncomputable def sec08AxialWBracket (c : ℝ) (A q : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x / 2 + deriv A x + deriv q x) ^ 2 +
    (Real.exp (-A x) - 2 * deriv (deriv A) x - (3 / 2 : ℝ) * deriv A x ^ 2) +
    (c + x ^ 2 / 4 + A x + q x) - 3

lemma axialMet_wBracket (c : ℝ) (A q : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (hq : ContDiff ℝ ∞ q) (p : Sec07CylModel) :
    wEntropyBracket 3 1
        (metricScalarAt (I := CylModelI) (M := Sec07CylModel) (axialMet A hA))
        (normGradSqFun (I := CylModelI) (M := Sec07CylModel) (axialMet A hA)
          (axialPot c A q))
        (axialPot c A q) p =
      sec08AxialWBracket c A q p.2 := by
  unfold wEntropyBracket sec08AxialWBracket
  rw [axialMet_scalar A hA p, axialMet_normGradSq_potential c A q hA hq p]
  unfold axialPot
  ring

/-- Normalized Perelman mass `modelMassQuot` of `(g_A, f_{c,A,q})` is `∫ e^{-q} dμ`. -/
theorem modelMassQuot_axialMet (Gq : CylDeckGroup.{u}) (A q : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (_hq : ContDiff ℝ ∞ q) {R : ℝ} (_hR : 0 < R)
    (_hq_supp : ∀ x : ℝ, R ≤ |x| → q x = 0) :
    modelMassQuot Gq (axialMet A hA) (axialPot Gq.c A q) =
      ∫ p : Sec07CylModel, Real.exp (-q p.2) ∂cylMeasure := by
  unfold modelMassQuot modelMass
  rw [axialMet_volume A hA]
  rw [show (fun p : Sec07CylModel => ENNReal.ofReal (Real.exp (A p.2))) =
      fun p => ((Real.exp (A p.2)).toNNReal : ENNReal) by
    funext p
    rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le,
      Real.toNNReal_of_nonneg (Real.exp_pos _).le]]
  have hmeasA : @Measurable Sec07CylModel NNReal
      DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
      NNReal.measurableSpace (fun p => (Real.exp (A p.2)).toNNReal) := by
    have hcont : Continuous fun p : Sec07CylModel => Real.exp (A p.2) :=
      Real.continuous_exp.comp (hA.continuous.comp continuous_snd)
    have hm : @Measurable Sec07CylModel ℝ
        DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
        Real.measurableSpace (fun p : Sec07CylModel => Real.exp (A p.2)) :=
      @Continuous.measurable Sec07CylModel ℝ _ _
        sec08CloseCylOpensMeasurable _ Real.measurableSpace _ _ hcont
    exact hm.real_toNNReal
  rw [@integral_withDensity_eq_integral_smul Sec07CylModel ℝ
    DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
    (riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) cylMetric)
    _ _ (fun p : Sec07CylModel => (Real.exp (A p.2)).toNNReal) hmeasA
    (fun p => Real.exp (-(axialPot Gq.c A q p)))]
  have hrew : (4 * Real.pi) ^ (-(3 / 2 : ℝ)) *
      (∫ p : Sec07CylModel, (Real.exp (A p.2)).toNNReal • Real.exp (-(axialPot Gq.c A q p))
        ∂riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) cylMetric) =
      (2 * Real.exp (-Gq.c)) *
        ∫ p : Sec07CylModel, cylDensity p * Real.exp (-q p.2)
          ∂riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) cylMetric := by
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1
    funext p
    rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, smul_eq_mul]
    have hd := perelmanDensity_cylPotential_zero p
    unfold perelmanDensity perelmanDensityPrefactor at hd
    have hd' : (4 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-(0 + p.2 ^ 2 / 4)) =
        2 * cylDensity p := by
      have hc0 : cylPotential 0 p = 0 + p.2 ^ 2 / 4 := cylPotential_apply 0 p
      rw [hc0] at hd
      change (4 * Real.pi * 1) ^ (-((3 : ℕ) : ℝ) / 2) *
          Real.exp (-(0 + p.2 ^ 2 / 4)) = 2 * cylDensity p at hd
      simpa only [mul_one, show ((3 : ℕ) : ℝ) = 3 by norm_num,
        show (-(3 : ℝ) / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num] using hd
    have hexp : Real.exp (A p.2) * Real.exp (-(axialPot Gq.c A q p)) =
        Real.exp (-Gq.c) * Real.exp (-q p.2) * Real.exp (-(0 + p.2 ^ 2 / 4)) := by
      unfold axialPot
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc (4 * Real.pi) ^ (-(3 / 2 : ℝ)) *
          (Real.exp (A p.2) * Real.exp (-(axialPot Gq.c A q p)))
        = (4 * Real.pi) ^ (-(3 / 2 : ℝ)) *
            (Real.exp (-Gq.c) * Real.exp (-q p.2) * Real.exp (-(0 + p.2 ^ 2 / 4))) := by
            rw [hexp]
      _ = Real.exp (-Gq.c) * Real.exp (-q p.2) *
            ((4 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-(0 + p.2 ^ 2 / 4))) := by ring
      _ = Real.exp (-Gq.c) * Real.exp (-q p.2) * (2 * cylDensity p) := by rw [hd']
      _ = 2 * Real.exp (-Gq.c) * (cylDensity p * Real.exp (-q p.2)) := by ring
  have hmeas_cyl : @Measurable Sec07CylModel NNReal
      DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
      NNReal.measurableSpace (fun p => (cylDensity p).toNNReal) := by
    have hcont : Continuous fun p : Sec07CylModel => cylDensity p := by
      unfold cylDensity
      fun_prop
    have hm : @Measurable Sec07CylModel ℝ
        DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
        Real.measurableSpace (fun p : Sec07CylModel => cylDensity p) :=
      @Continuous.measurable Sec07CylModel ℝ _ _
        sec08CloseCylOpensMeasurable _ Real.measurableSpace _ _ hcont
    exact hm.real_toNNReal
  have hcyl_nn : ∀ p : Sec07CylModel, 0 ≤ cylDensity p := fun p => by
    unfold cylDensity
    positivity
  have hcyl_eq : (∫ p : Sec07CylModel, cylDensity p * Real.exp (-q p.2)
        ∂riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) cylMetric) =
      ∫ p : Sec07CylModel, Real.exp (-q p.2) ∂cylMeasure := by
    rw [cylMeasure]
    rw [show (fun p : Sec07CylModel => ENNReal.ofReal (cylDensity p)) =
        fun p => ((cylDensity p).toNNReal : ENNReal) by
      funext p
      rw [ENNReal.ofReal_eq_coe_nnreal (hcyl_nn p), Real.toNNReal_of_nonneg (hcyl_nn p)]]
    rw [@integral_withDensity_eq_integral_smul Sec07CylModel ℝ
      DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
      (riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) cylMetric)
      _ _ (fun p : Sec07CylModel => (cylDensity p).toNNReal) hmeas_cyl
      (fun p => Real.exp (-q p.2))]
    congr 1
    funext p
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hcyl_nn p), smul_eq_mul]
  rw [hrew, hcyl_eq, two_exp_neg_c Gq]
  have hd : (Nat.card Gq.Γ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Gq.Γ)).ne'
  field_simp [hd]

/-- Exact axial warped-product `J`-identity (`paper/generic-type-i.tex:3859-3886`):
for compactly supported `C^∞` axial perturbations `A, q : ℝ → ℝ`,
`W_quot(g_A, f_{c,A,q}) - (θ - 1) M_quot(g_A, f_{c,A,q}) =
  ∫ exp(-q) (exp(-A) + A + q - (1/2) (A')² + (q')²) dμ`. -/
theorem modelWQuot_axialMet_eq (Gq : CylDeckGroup.{u}) (A q : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hq : ContDiff ℝ ∞ q) {R : ℝ} (hR : 0 < R)
    (hA_supp : ∀ x : ℝ, R ≤ |x| → A x = 0)
    (hq_supp : ∀ x : ℝ, R ≤ |x| → q x = 0) :
    modelWQuot Gq (axialMet A hA) (axialPot Gq.c A q) -
        (Gq.c - 2) * modelMassQuot Gq (axialMet A hA) (axialPot Gq.c A q) =
      ∫ p : Sec07CylModel,
        Real.exp (-q p.2) *
          (Real.exp (-A p.2) + A p.2 + q p.2 - (1 / 2 : ℝ) * deriv A p.2 ^ 2 +
            deriv q p.2 ^ 2) ∂cylMeasure := by
  have hW_eq : modelW (axialMet A hA) (axialPot Gq.c A q) =
      (Nat.card Gq.Γ : ℝ) *
        ∫ p : Sec07CylModel,
          Real.exp (-q p.2) * sec08AxialWBracket Gq.c A q p.2 ∂cylMeasure := by
    unfold modelW
    rw [DifferentialGeometry.RicciFlow.bamlerWFunctional_eq_bamler_integral]
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
    rw [hdim]
    have hbracket : ∀ p : Sec07CylModel,
        1 * ((axialMet A hA).inner p
          (gradientFun (I := CylModelI) (M := Sec07CylModel) (axialMet A hA)
            (axialPot Gq.c A q) p)
          (gradientFun (I := CylModelI) (M := Sec07CylModel) (axialMet A hA)
            (axialPot Gq.c A q) p) +
          metricScalarAt (I := CylModelI) (M := Sec07CylModel) (axialMet A hA) p) +
          axialPot Gq.c A q p - ((3 : ℕ) : ℝ) =
        sec08AxialWBracket Gq.c A q p.2 := by
      intro p
      have h1 : (axialMet A hA).inner p
          (gradientFun (I := CylModelI) (M := Sec07CylModel) (axialMet A hA)
            (axialPot Gq.c A q) p)
          (gradientFun (I := CylModelI) (M := Sec07CylModel) (axialMet A hA)
            (axialPot Gq.c A q) p) =
          normGradSqFun (I := CylModelI) (M := Sec07CylModel) (axialMet A hA)
            (axialPot Gq.c A q) p := by
        rw [normGradSqFun_def, DifferentialGeometry.Geometry.Connection.gradient_eq_gradFun]
      rw [h1, add_comm (normGradSqFun _ _ _)]
      simpa only [wEntropyBracket] using axialMet_wBracket Gq.c A q hA hq p
    rw [show (∫ p : Sec07CylModel,
          1 * ((axialMet A hA).inner p
            (gradientFun (I := CylModelI) (M := Sec07CylModel) (axialMet A hA)
              (axialPot Gq.c A q) p)
            (gradientFun (I := CylModelI) (M := Sec07CylModel) (axialMet A hA)
              (axialPot Gq.c A q) p) +
            metricScalarAt (I := CylModelI) (M := Sec07CylModel) (axialMet A hA) p) +
            axialPot Gq.c A q p - ((3 : ℕ) : ℝ)
          ∂perelmanWeightedMeasure
            (riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) (axialMet A hA))
            3 1 (axialPot Gq.c A q)) =
        ∫ p : Sec07CylModel, sec08AxialWBracket Gq.c A q p.2
          ∂perelmanWeightedMeasure
            (riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) (axialMet A hA))
            3 1 (axialPot Gq.c A q) by
      congr 1
      funext p
      exact hbracket p]
    rw [perelman_axialMet_potential Gq.c A q hA hq]
    rw [show (fun p : Sec07CylModel => ENNReal.ofReal (Real.exp (-q p.2))) =
        fun p => ((Real.exp (-q p.2)).toNNReal : ENNReal) by
      funext p
      rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le,
        Real.toNNReal_of_nonneg (Real.exp_pos _).le]]
    have hmeas_q : @Measurable Sec07CylModel NNReal
        DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
        NNReal.measurableSpace (fun p => (Real.exp (-q p.2)).toNNReal) := by
      have hcont : Continuous fun p : Sec07CylModel => Real.exp (-q p.2) :=
        Real.continuous_exp.comp (hq.continuous.comp continuous_snd).neg
      have hm : @Measurable Sec07CylModel ℝ
        DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
        Real.measurableSpace (fun p : Sec07CylModel => Real.exp (-q p.2)) :=
        @Continuous.measurable Sec07CylModel ℝ _ _
          sec08CloseCylOpensMeasurable _ Real.measurableSpace _ _ hcont
      exact hm.real_toNNReal
    rw [@integral_withDensity_eq_integral_smul Sec07CylModel ℝ
      DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
      (ENNReal.ofReal (2 * Real.exp (-Gq.c)) • cylMeasure)
      _ _ (fun p : Sec07CylModel => (Real.exp (-q p.2)).toNNReal) hmeas_q
      (fun p => sec08AxialWBracket Gq.c A q p.2)]
    rw [integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (Real.exp_pos _).le), two_exp_neg_c Gq]
    congr 1
    congr 1
    funext p
    rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, smul_eq_mul]
  have hWQuot : modelWQuot Gq (axialMet A hA) (axialPot Gq.c A q) =
      ∫ p : Sec07CylModel,
        Real.exp (-q p.2) * sec08AxialWBracket Gq.c A q p.2 ∂cylMeasure := by
    unfold modelWQuot
    rw [hW_eq]
    have hd : (Nat.card Gq.Γ : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := Gq.Γ)).ne'
    field_simp [hd]
  rw [hWQuot, modelMassQuot_axialMet Gq A q hA hq hR hq_supp]
  have hderiv_zero : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → (∀ x : ℝ, R ≤ |x| → g x = 0) →
      ∀ x : ℝ, R + 1 ≤ |x| → deriv g x = 0 := by
    intro g hg hg_supp x hx
    have hgt : R < |x| := by linarith
    have hnhds : g =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hgt)] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      exact hg_supp y (by
        have := abs_sub_abs_le_abs_sub x y
        rw [abs_sub_comm x y] at this
        linarith)
    rw [hnhds.deriv_eq]
    simp
  have hdA_cd : ContDiff ℝ ∞ (deriv A) := (contDiff_infty_iff_deriv.mp hA).2
  have hddA_cd : ContDiff ℝ ∞ (deriv (deriv A)) := (contDiff_infty_iff_deriv.mp hdA_cd).2
  have hdq_cd : ContDiff ℝ ∞ (deriv q) := (contDiff_infty_iff_deriv.mp hq).2
  have hdA_supp : ∀ x : ℝ, R + 1 ≤ |x| → deriv A x = 0 := hderiv_zero hA hA_supp
  have hddA_supp : ∀ x : ℝ, R + 2 ≤ |x| → deriv (deriv A) x = 0 :=
    fun x hx => by
      have hgt : R + 1 < |x| := by linarith
      have hnhds : deriv A =ᶠ[𝓝 x] 0 := by
        filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hgt)] with y hy
        rw [Metric.mem_ball, Real.dist_eq] at hy
        exact hdA_supp y (by
          have := abs_sub_abs_le_abs_sub x y
          rw [abs_sub_comm x y] at this
          linarith)
      rw [hnhds.deriv_eq]
      simp
  have hdq_supp : ∀ x : ℝ, R + 1 ≤ |x| → deriv q x = 0 := hderiv_zero hq hq_supp
  let R2 : ℝ := R + 2
  have hR2 : 0 < R2 := by positivity
  let wRem : ℝ → ℝ := fun x =>
    Real.exp (-q x) *
      (Real.exp (-A x) + A x + q x - (1 / 2 : ℝ) * deriv A x ^ 2 + deriv q x ^ 2) - 1
  let wIBP : ℝ → ℝ := fun x =>
    (Real.exp (-q x) - 1) * (x ^ 2 / 2 - 1) +
      Real.exp (-q x) *
        (x * deriv A x + 2 * deriv A x * deriv q x - 2 * deriv (deriv A) x + x * deriv q x)
  have hwRem_cont : Continuous wRem := by
    have hAc := hA.continuous
    have hqc := hq.continuous
    have hdAc := hdA_cd.continuous
    have hdqc := hdq_cd.continuous
    dsimp only [wRem]
    fun_prop
  have hwRem_supp : ∀ x : ℝ, R2 ≤ |x| → wRem x = 0 := by
    intro x hx
    have hxR : R ≤ |x| := by linarith
    have hxR1 : R + 1 ≤ |x| := by linarith
    dsimp only [wRem]
    rw [hq_supp x hxR, hA_supp x hxR, hdA_supp x hxR1, hdq_supp x hxR1]
    norm_num
  have hwIBP_cont : Continuous wIBP := by
    have hqc := hq.continuous
    have hdAc := hdA_cd.continuous
    have hddAc := hddA_cd.continuous
    have hdqc := hdq_cd.continuous
    dsimp only [wIBP]
    fun_prop
  have hwIBP_supp : ∀ x : ℝ, R2 ≤ |x| → wIBP x = 0 := by
    intro x hx
    have hxR : R ≤ |x| := by linarith
    have hxR1 : R + 1 ≤ |x| := by linarith
    have hxR2 : R + 2 ≤ |x| := hx
    dsimp only [wIBP]
    rw [hq_supp x hxR, hdA_supp x hxR1, hddA_supp x hxR2, hdq_supp x hxR1]
    norm_num
  have hqRem_cont : Continuous (fun x : ℝ => Real.exp (-q x) - 1) :=
    (Real.continuous_exp.comp hq.continuous.neg).sub continuous_const
  have hqRem_supp : ∀ x : ℝ, R2 ≤ |x| → Real.exp (-q x) - 1 = 0 := by
    intro x hx
    rw [hq_supp x (by linarith)]
    norm_num
  obtain ⟨Bq, hBq_nn, hq_bd⟩ := sec08_bounded_of_compactSupp hqRem_cont hR2 hqRem_supp
  obtain ⟨Brem, hBrem_nn, hrem_bd⟩ := sec08_bounded_of_compactSupp hwRem_cont hR2 hwRem_supp
  obtain ⟨BIBP, hBIBP_nn, hIBP_bd⟩ := sec08_bounded_of_compactSupp hwIBP_cont hR2 hwIBP_supp
  have hcyl_qrem := (sec08_cylMeasure_axial_bounded hqRem_cont hBq_nn hq_bd).1
  have hcyl_rem := (sec08_cylMeasure_axial_bounded hwRem_cont hBrem_nn hrem_bd).1
  have hcyl_IBP := sec08_cylMeasure_axial_bounded hwIBP_cont hBIBP_nn hIBP_bd
  let G0 : ℝ → ℝ := fun x =>
    (-x * (Real.exp (-q x) - 1) - 2 * deriv A x * Real.exp (-q x)) *
      DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity x
  have hG0_cd : ContDiff ℝ 1 G0 := by
    have hqc : ContDiff ℝ 1 q := hq.of_le (by simp)
    have hdAc : ContDiff ℝ 1 (deriv A) := hdA_cd.of_le (by simp)
    have hdens_cd : ContDiff ℝ 1 DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity := by
      have heq : DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity =
          fun y : ℝ => (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
        funext y
        rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]
      rw [heq]
      fun_prop
    dsimp only [G0]
    fun_prop
  have hG0_supp : ∀ x : ℝ, R2 ≤ |x| → G0 x = 0 := by
    intro x hx
    dsimp only [G0]
    rw [hq_supp x (by linarith), hdA_supp x (by linarith)]
    norm_num
  have hG0_deriv : ∀ x : ℝ, deriv G0 x =
      wIBP x * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity x := by
    intro x
    have hdq : HasDerivAt q (deriv q x) x := ((hq.differentiable (by simp)) x).hasDerivAt
    have hddA : HasDerivAt (deriv A) (deriv (deriv A) x) x :=
      ((hdA_cd.differentiable (by simp)) x).hasDerivAt
    have hexp_q : HasDerivAt (fun t : ℝ => Real.exp (-q t))
        (-deriv q x * Real.exp (-q x)) x := by
      convert (hdq.neg).exp using 1
      simp only [Pi.neg_apply]
      ring
    have hterm1 : HasDerivAt (fun t : ℝ => -t * (Real.exp (-q t) - 1))
        (-(Real.exp (-q x) - 1) + -x * (-deriv q x * Real.exp (-q x))) x := by
      convert ((hasDerivAt_id x).neg).mul (hexp_q.sub_const 1) using 1
      · funext t
        simp only [Pi.mul_apply, Pi.neg_apply, id_eq]
      · simp only [id_eq, Pi.neg_apply]
        ring
    have hterm2 : HasDerivAt (fun t : ℝ => 2 * deriv A t * Real.exp (-q t))
        (2 * deriv (deriv A) x * Real.exp (-q x) +
          2 * deriv A x * (-deriv q x * Real.exp (-q x))) x :=
      (hddA.const_mul 2).mul hexp_q
    have hdens_der : HasDerivAt DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity
        (-(x / 2) * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity x) x := by
      have heq : DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity =
          fun y : ℝ => (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
        funext y
        rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]
      rw [heq]
      have hsq : HasDerivAt (fun y : ℝ => -(1 / 4 : ℝ) * y ^ 2) (-(x / 2)) x := by
        have := (hasDerivAt_pow (𝕜 := ℝ) 2 x).const_mul (-(1 / 4 : ℝ))
        convert this using 1
        ring
      have hexp := (hsq.exp).const_mul ((4 * Real.pi) ^ (-(1 : ℝ) / 2))
      convert hexp using 1
      dsimp only
      ring
    have hG0_has : HasDerivAt G0
        (((-(Real.exp (-q x) - 1) + -x * (-deriv q x * Real.exp (-q x))) -
            (2 * deriv (deriv A) x * Real.exp (-q x) +
              2 * deriv A x * (-deriv q x * Real.exp (-q x)))) *
            DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity x +
          (-x * (Real.exp (-q x) - 1) - 2 * deriv A x * Real.exp (-q x)) *
            (-(x / 2) * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity x)) x :=
      (hterm1.sub hterm2).mul hdens_der
    rw [hG0_has.deriv]
    dsimp only [wIBP]
    ring
  have hIBP_zero : (∫ p : Sec07CylModel, wIBP p.2 ∂cylMeasure) = 0 := by
    rw [hcyl_IBP.2]
    have hftc := (sec08_integral_deriv_eq_zero_of_compactSupp hG0_cd hR2 hG0_supp).2
    simpa only [hG0_deriv] using hftc
  have hcyl_one : Integrable (fun _ : Sec07CylModel => (1 : ℝ)) cylMeasure := integrable_const 1
  have hcyl_x2 : Integrable (fun p : Sec07CylModel => p.2 ^ 2 / 2 - 1) cylMeasure :=
    (integrable_cylMeasure_x_sq.div_const 2).sub hcyl_one
  have hx2_zero : (∫ p : Sec07CylModel, (p.2 ^ 2 / 2 - 1) ∂cylMeasure) = 0 := by
    rw [integral_sub (integrable_cylMeasure_x_sq.div_const 2) hcyl_one]
    have h1 : (∫ p : Sec07CylModel, p.2 ^ 2 / 2 ∂cylMeasure) = 1 := by
      rw [show (fun p : Sec07CylModel => p.2 ^ 2 / 2) = fun p => (1 / 2 : ℝ) * p.2 ^ 2 by
        funext p; ring]
      rw [integral_const_mul, integral_cylMeasure_x_sq]
      norm_num
    have h2 : (∫ _p : Sec07CylModel, (1 : ℝ) ∂cylMeasure) = 1 := integral_cylMeasure_one
    linarith
  have hcyl_eq : Integrable (fun p : Sec07CylModel => Real.exp (-q p.2)) cylMeasure := by
    have hfun : (fun p : Sec07CylModel => Real.exp (-q p.2)) =
        (fun p : Sec07CylModel => Real.exp (-q p.2) - 1) + (fun _ => (1 : ℝ)) := by
      funext p
      rw [Pi.add_apply]
      ring
    rw [hfun]
    exact hcyl_qrem.add hcyl_one
  have hcyl_rhs : Integrable (fun p : Sec07CylModel =>
      Real.exp (-q p.2) *
        (Real.exp (-A p.2) + A p.2 + q p.2 - (1 / 2 : ℝ) * deriv A p.2 ^ 2 +
          deriv q p.2 ^ 2)) cylMeasure := by
    have hfun : (fun p : Sec07CylModel => Real.exp (-q p.2) *
          (Real.exp (-A p.2) + A p.2 + q p.2 - (1 / 2 : ℝ) * deriv A p.2 ^ 2 +
            deriv q p.2 ^ 2)) =
        (fun p : Sec07CylModel => wRem p.2) + (fun _ => (1 : ℝ)) := by
      funext p
      rw [Pi.add_apply]
      dsimp only [wRem]
      ring
    rw [hfun]
    exact hcyl_rem.add hcyl_one
  have hsplit_fun : (fun p : Sec07CylModel =>
        Real.exp (-q p.2) * sec08AxialWBracket Gq.c A q p.2) =
      fun p : Sec07CylModel =>
        (p.2 ^ 2 / 2 - 1) + (Gq.c - 2) * Real.exp (-q p.2) +
          (Real.exp (-q p.2) *
            (Real.exp (-A p.2) + A p.2 + q p.2 - (1 / 2 : ℝ) * deriv A p.2 ^ 2 +
              deriv q p.2 ^ 2)) + wIBP p.2 := by
    funext p
    dsimp only [sec08AxialWBracket, wIBP]
    ring
  rw [hsplit_fun]
  have hint_12 : Integrable (fun p : Sec07CylModel =>
      (p.2 ^ 2 / 2 - 1) + (Gq.c - 2) * Real.exp (-q p.2)) cylMeasure :=
    hcyl_x2.add (hcyl_eq.const_mul (Gq.c - 2))
  have hint_123 : Integrable (fun p : Sec07CylModel =>
      (p.2 ^ 2 / 2 - 1) + (Gq.c - 2) * Real.exp (-q p.2) +
        Real.exp (-q p.2) *
          (Real.exp (-A p.2) + A p.2 + q p.2 - (1 / 2 : ℝ) * deriv A p.2 ^ 2 +
            deriv q p.2 ^ 2)) cylMeasure :=
    hint_12.add hcyl_rhs
  rw [integral_add hint_123 hcyl_IBP.1, integral_add hint_12 hcyl_rhs,
    integral_add hcyl_x2 (hcyl_eq.const_mul (Gq.c - 2)), integral_const_mul,
    hx2_zero, hIBP_zero]
  ring

/-- Elementary bound `|exp u - 1| ≤ |u| * exp |u|` for all `u : ℝ`. -/
private lemma sec08_abs_exp_sub_one_le (u : ℝ) :
    |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  have h1 : Real.exp u - 1 ≤ |u| * Real.exp |u| := by
    have hle : u ≤ |u| := le_abs_self u
    have hexp : Real.exp (-|u|) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith [abs_nonneg u]
    have hmul : 1 - Real.exp (-u) ≤ |u| := by
      have hm := Real.add_one_le_exp (-u)
      have hsub : 1 - Real.exp (-u) ≤ u := by linarith
      exact le_trans hsub hle
    have hpos := Real.exp_pos |u|
    have hposu := Real.exp_pos u
    have hexpu : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr hle
    calc Real.exp u - 1 = Real.exp u * (1 - Real.exp (-u)) := by
            rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp |u| * |u| := by
            by_cases hneg : 0 ≤ 1 - Real.exp (-u)
            · exact mul_le_mul hexpu hmul hneg (Real.exp_pos _).le
            · push Not at hneg
              have hle0 : Real.exp u * (1 - Real.exp (-u)) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos hposu.le hneg.le
              exact le_trans hle0 (mul_nonneg hpos.le (abs_nonneg u))
      _ = |u| * Real.exp |u| := by ring
  have h2 : -(Real.exp u - 1) ≤ |u| * Real.exp |u| := by
    have hm : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
    have hle : -u ≤ |u| := neg_le_abs u
    have h1_le : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    calc -(Real.exp u - 1) = 1 - Real.exp u := by ring
      _ ≤ |u| := le_trans hm hle
      _ ≤ |u| * Real.exp |u| := le_mul_of_one_le_right (abs_nonneg u) h1_le
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma sec08_rfGaussianDensity_integrable :
    Integrable DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity (volume : Measure ℝ) := by
  have hpt : DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity =
      fun y : ℝ => (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
    funext y
    rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]
  rw [hpt]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _

private lemma sec08_rfGaussianDensity_continuous :
    Continuous DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity := by
  have hpt : DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity =
      fun y : ℝ => (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
    funext y
    rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]
  rw [hpt]
  fun_prop

private lemma sec08_fF_cyl_and_1D {L : ℝ} (hL : 0 ≤ L) (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (hA_supp : ∀ x : ℝ, L + 1 ≤ |x| → A x = 0) :
    let fF : ℝ → ℝ := fun x => Real.exp (-A x) + A x - (1 / 2 : ℝ) * deriv A x ^ 2
    Integrable (fun p : Sec07CylModel => fF p.2) cylMeasure ∧
      Integrable (fun y : ℝ =>
        fF y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y)
        (volume : Measure ℝ) ∧
      (∫ p : Sec07CylModel, fF p.2 ∂cylMeasure) =
        ∫ y : ℝ, fF y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
  intro fF
  have hdens_int := sec08_rfGaussianDensity_integrable
  have hdens_cont := sec08_rfGaussianDensity_continuous
  have hcont : Continuous (fun x : ℝ => fF x - 1) := by
    have hdA_cont : Continuous (deriv A) := (contDiff_infty_iff_deriv.mp hA).2.continuous
    have hAc := hA.continuous
    dsimp only [fF]
    fun_prop
  have hsupp : ∀ x : ℝ, L + 2 ≤ |x| → fF x - 1 = 0 := by
    intro x hx
    have hx1 : L + 1 ≤ |x| := by linarith
    have hdA_0 : deriv A x = 0 := by
      have hgt : L + 1 < |x| := by linarith
      have hnhds : A =ᶠ[𝓝 x] 0 := by
        filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hgt)] with y hy
        rw [Metric.mem_ball, Real.dist_eq] at hy
        exact hA_supp y (by
          have := abs_sub_abs_le_abs_sub x y
          rw [abs_sub_comm x y] at this
          linarith)
      rw [hnhds.deriv_eq]
      simp
    dsimp only [fF]
    rw [hA_supp x hx1, hdA_0]
    norm_num
  obtain ⟨B1, hB1, hB1_bd⟩ := sec08_bounded_of_compactSupp hcont (by linarith) hsupp
  have hbd := sec08_cylMeasure_axial_bounded hcont hB1 hB1_bd
  have hfun_cyl : (fun p : Sec07CylModel => fF p.2) =
      fun p : Sec07CylModel => (fF p.2 - 1) + 1 := by
    funext p; ring
  have hfF_cyl : Integrable (fun p : Sec07CylModel => fF p.2) cylMeasure := by
    rw [hfun_cyl]
    exact hbd.1.add (integrable_const 1)
  have hfF1_int : Integrable (fun y : ℝ =>
        (fF y - 1) * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y)
      (volume : Measure ℝ) := by
    refine Integrable.mono' (hdens_int.const_mul B1) ?_ ?_
    · exact (hcont.measurable.mul hdens_cont.measurable).aestronglyMeasurable
    · filter_upwards with y
      have hdens_nn : 0 ≤ DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
        rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdens_nn]
      exact mul_le_mul_of_nonneg_right (hB1_bd y) hdens_nn
  have hfun_1D : (fun y : ℝ => fF y *
        DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) =
      fun y : ℝ => (fF y - 1) * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y +
        DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
    funext y; ring
  have hfF_1D : Integrable (fun y : ℝ =>
        fF y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y)
      (volume : Measure ℝ) := by
    rw [hfun_1D]
    exact hfF1_int.add hdens_int
  refine ⟨hfF_cyl, hfF_1D, ?_⟩
  rw [hfun_cyl, integral_add hbd.1 (integrable_const 1), hbd.2, integral_cylMeasure_one,
    hfun_1D, integral_add hfF1_int hdens_int, sec08_integral_rfGaussianDensity]

private lemma sec08_fH_cyl_and_1D {a : ℝ} (ha_gt : -(1 / 4 : ℝ) < a) :
    let fH : ℝ → ℝ := fun x => Real.exp (-a * sec08H x) + a * sec08H x - 2 * a ^ 2 * x ^ 2
    Integrable (fun p : Sec07CylModel => fH p.2) cylMeasure ∧
      Integrable (fun y : ℝ =>
        fH y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y)
        (volume : Measure ℝ) ∧
      (∫ p : Sec07CylModel, fH p.2 ∂cylMeasure) =
        ∫ y : ℝ, fH y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
  intro fH
  have hdens_int := sec08_rfGaussianDensity_integrable
  have hdens_cont := sec08_rfGaussianDensity_continuous
  have hI0_int : Integrable (fun x : ℝ => Real.exp (-(1 / 32 : ℝ) * x ^ 2))
      (volume : Measure ℝ) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 32)
  have hx2_rf_int : Integrable (fun y : ℝ =>
        y ^ 2 * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y)
      (volume : Measure ℝ) := by
    refine Integrable.mono' (hI0_int.const_mul ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * 32)) ?_ ?_
    · exact ((continuous_pow 2).mul hdens_cont).aestronglyMeasurable
    · filter_upwards with y
      have hdens_nn : 0 ≤ DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
        rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg y) hdens_nn)]
      have hy32 : y ^ 2 ≤ 32 * Real.exp (y ^ 2 / 32) := by
        have := Real.add_one_le_exp (y ^ 2 / 32)
        linarith
      have hrexp : Real.exp (y ^ 2 / 32) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) ≤
          Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
      rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]
      have hpospi : 0 ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) := by positivity
      calc y ^ 2 * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2))
          ≤ (32 * Real.exp (y ^ 2 / 32)) *
              ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2)) :=
            mul_le_mul_of_nonneg_right hy32 (mul_nonneg hpospi (Real.exp_pos _).le)
        _ = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 32 *
              (Real.exp (y ^ 2 / 32) * Real.exp (-(1 / 4 : ℝ) * y ^ 2)) := by ring
        _ ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 32 * Real.exp (-(1 / 32 : ℝ) * y ^ 2) :=
            mul_le_mul_of_nonneg_left hrexp (mul_nonneg hpospi (by norm_num))
  have hx2_eq_1D : (∫ p : Sec07CylModel, p.2 ^ 2 ∂cylMeasure) =
      ∫ y : ℝ, y ^ 2 * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
    rw [integral_cylMeasure_axial_nonneg (fun y : ℝ => y ^ 2) (by fun_prop) (fun y => sq_nonneg y)
      hx2_rf_int]
    exact DifferentialGeometry.Analysis.Gaussian.integral_rfGaussian_eq_integral_density
      (fun y : ℝ => y ^ 2)
  have hH_rf_int : Integrable (fun y : ℝ =>
        sec08H y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y)
      (volume : Measure ℝ) := by
    have hfun : (fun y : ℝ =>
          sec08H y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) =
        fun y : ℝ => y ^ 2 * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y -
          2 * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
      funext y; unfold sec08H; ring
    rw [hfun]
    exact hx2_rf_int.sub (hdens_int.const_mul 2)
  have hH_eq_1D : (∫ p : Sec07CylModel, sec08H p.2 ∂cylMeasure) =
      ∫ y : ℝ, sec08H y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
    have hLHS : (∫ p : Sec07CylModel, sec08H p.2 ∂cylMeasure) = 0 := by
      simpa only [modelH_eq_sec08H] using integral_cylMeasure_modelH
    have hRHS : (∫ y : ℝ, sec08H y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) =
        0 := by
      have hfun : (fun y : ℝ =>
            sec08H y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) =
          fun y : ℝ => y ^ 2 * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y -
            2 * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
        funext y; unfold sec08H; ring
      rw [hfun, integral_sub hx2_rf_int (hdens_int.const_mul 2), integral_const_mul,
        sec08_integral_rfGaussianDensity, ← hx2_eq_1D, integral_cylMeasure_x_sq]
      norm_num
    rw [hLHS, hRHS]
  have hexp_rf_int : Integrable (fun y : ℝ =>
        Real.exp (-a * sec08H y) * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y)
      (volume : Measure ℝ) := by
    have hb : 0 < a + 1 / 4 := by linarith
    have hpt : (fun y : ℝ => Real.exp (-a * sec08H y) *
          DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) =
        fun y : ℝ => Real.exp (2 * a) *
          ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(a + 1 / 4) * y ^ 2)) := by
      funext y
      rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]
      rw [show -a * sec08H y = 2 * a + -a * y ^ 2 by unfold sec08H; ring]
      rw [Real.exp_add, show -(a + 1 / 4) * y ^ 2 = -a * y ^ 2 + -(1 / 4 : ℝ) * y ^ 2 by ring,
        Real.exp_add]
      ring
    rw [hpt]
    exact ((integrable_exp_neg_mul_sq hb).const_mul _).const_mul _
  have hexp_eq_1D : (∫ p : Sec07CylModel, Real.exp (-a * sec08H p.2) ∂cylMeasure) =
      ∫ y : ℝ, Real.exp (-a * sec08H y) *
        DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
    have hfm : Measurable (fun y : ℝ => Real.exp (-a * sec08H y)) := by
      unfold sec08H; fun_prop
    rw [integral_cylMeasure_axial_nonneg (fun y => Real.exp (-a * sec08H y)) hfm
      (fun y => (Real.exp_pos _).le) hexp_rf_int]
    exact DifferentialGeometry.Analysis.Gaussian.integral_rfGaussian_eq_integral_density
      (fun y => Real.exp (-a * sec08H y))
  have h1 : Integrable (fun p : Sec07CylModel => Real.exp (-a * sec08H p.2)) cylMeasure := by
    simpa only [neg_mul] using sec08IntegrableExpNegH ha_gt
  have h2 : Integrable (fun p : Sec07CylModel => a * sec08H p.2) cylMeasure := by
    unfold sec08H; exact ((integrable_cylMeasure_x_sq.sub (integrable_const 2)).const_mul a)
  have h3 : Integrable (fun p : Sec07CylModel => 2 * a ^ 2 * p.2 ^ 2) cylMeasure :=
    integrable_cylMeasure_x_sq.const_mul (2 * a ^ 2)
  have h12_cyl : Integrable (fun p : Sec07CylModel =>
      Real.exp (-a * sec08H p.2) + a * sec08H p.2) cylMeasure := h1.add h2
  have h12_1D : Integrable (fun y : ℝ =>
        Real.exp (-a * sec08H y) * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y +
          a * (sec08H y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y))
      (volume : Measure ℝ) :=
    hexp_rf_int.add (hH_rf_int.const_mul a)
  have hfun_cyl : (fun p : Sec07CylModel => fH p.2) =
      fun p : Sec07CylModel =>
        (Real.exp (-a * sec08H p.2) + a * sec08H p.2) - 2 * a ^ 2 * p.2 ^ 2 := rfl
  have hfun_1D : (fun y : ℝ =>
        fH y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) =
      fun y : ℝ =>
        (Real.exp (-a * sec08H y) * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y +
          a * (sec08H y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y)) -
          (2 * a ^ 2) * (y ^ 2 * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) := by
    funext y; dsimp only [fH]; ring
  have hfH_cyl : Integrable (fun p : Sec07CylModel => fH p.2) cylMeasure := by
    rw [hfun_cyl]; exact h12_cyl.sub h3
  have hfH_1D : Integrable (fun y : ℝ =>
        fH y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y)
      (volume : Measure ℝ) := by
    rw [hfun_1D]
    exact h12_1D.sub (hx2_rf_int.const_mul (2 * a ^ 2))
  refine ⟨hfH_cyl, hfH_1D, ?_⟩
  rw [hfun_cyl, integral_sub h12_cyl h3, integral_add h1 h2, hfun_1D,
    integral_sub h12_1D (hx2_rf_int.const_mul (2 * a ^ 2)),
    integral_add hexp_rf_int (hH_rf_int.const_mul a)]
  have hc2 : (∫ p : Sec07CylModel, a * sec08H p.2 ∂cylMeasure) =
      ∫ y : ℝ, a * (sec08H y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) := by
    rw [integral_const_mul, integral_const_mul, hH_eq_1D]
  have hc3 : (∫ p : Sec07CylModel, 2 * a ^ 2 * p.2 ^ 2 ∂cylMeasure) =
      ∫ y : ℝ, (2 * a ^ 2) * (y ^ 2 *
        DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) := by
    rw [integral_const_mul, integral_const_mul, hx2_eq_1D]
  rw [hexp_eq_1D, hc2, hc3]

private lemma sec08_gDiff_tail_pt_bd {L C_F a : ℝ} (hL : 1 ≤ L) (hCF : 0 ≤ C_F)
    (ha : |a| ≤ 1 / (16 * max C_F 1 * (1 + L) ^ 2))
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hF_eq : ∀ x : ℝ, |x| ≤ L → F x = sec08H x)
    (hF_bd : ∀ x : ℝ, |F x| ≤ C_F * (1 + L) ^ 2 ∧ |deriv F x| ≤ C_F * (1 + L)) (y : ℝ) :
    |((Real.exp (-(a * F y)) + a * F y - (1 / 2 : ℝ) * deriv (fun x => a * F x) y ^ 2) -
        (Real.exp (-a * sec08H y) + a * sec08H y - 2 * a ^ 2 * y ^ 2)) *
        DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y| ≤
      ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * (5 * C_F + 132) *
        (|a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8))) * Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by
  let A : ℝ → ℝ := fun x => a * F x
  let fF : ℝ → ℝ := fun x => Real.exp (-A x) + A x - (1 / 2 : ℝ) * deriv A x ^ 2
  let fH : ℝ → ℝ := fun x => Real.exp (-a * sec08H x) + a * sec08H x - 2 * a ^ 2 * x ^ 2
  let gDiff : ℝ → ℝ := fun x => fF x - fH x
  let C1 : ℝ := max C_F 1
  have hC1_ge1 : 1 ≤ C1 := le_max_right _ _
  have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one hC1_ge1
  have ha_L2 : |a| * (1 + L) ^ 2 ≤ 1 / 16 := by
    have h1 := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (1 + L) ^ 2)
    have h2 : (1 / (16 * max C_F 1 * (1 + L) ^ 2)) * (1 + L) ^ 2 = 1 / (16 * C1) := by
      have hne : 1 + L ≠ 0 := by linarith
      dsimp only [C1]; field_simp [hne, hC1_pos.ne']
    have h3 : 1 / (16 * C1) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) (by linarith)
    exact le_trans h1 (le_trans (le_of_eq h2) h3)
  have ha_CF_L2 : C_F * |a| * (1 + L) ^ 2 ≤ 1 / 16 := by
    have h1 := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ C_F * (1 + L) ^ 2)
    have h2 : (1 / (16 * max C_F 1 * (1 + L) ^ 2)) * (C_F * (1 + L) ^ 2) = C_F / (16 * C1) := by
      have hne : 1 + L ≠ 0 := by linarith
      dsimp only [C1]; field_simp [hne, hC1_pos.ne']
    have h3 : C_F / (16 * C1) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]
      have : C_F ≤ C1 := le_max_left _ _
      linarith
    calc C_F * |a| * (1 + L) ^ 2 = |a| * (C_F * (1 + L) ^ 2) := by ring
      _ ≤ 1 / (16 * max C_F 1 * (1 + L) ^ 2) * (C_F * (1 + L) ^ 2) := h1
      _ = C_F / (16 * C1) := h2
      _ ≤ 1 / 16 := h3
  have ha_le16 : |a| ≤ 1 / 16 := by
    have h4 : (4 : ℝ) ≤ (1 + L) ^ 2 := by nlinarith
    have := ha_L2
    nlinarith [abs_nonneg a]
  have hdens_nn : 0 ≤ DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
    rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]; positivity
  by_cases hy : |y| < L
  · have hzero : gDiff y = 0 := by
      have hnhds : F =ᶠ[𝓝 y] sec08H := by
        filter_upwards [Metric.ball_mem_nhds y (sub_pos.mpr hy)] with z hz
        rw [Metric.mem_ball, Real.dist_eq] at hz
        exact hF_eq z (by have := abs_sub_abs_le_abs_sub z y; linarith)
      have hdF : deriv F y = 2 * y := by
        rw [hnhds.deriv_eq]
        have hs : HasDerivAt sec08H (2 * y) y := by
          unfold sec08H
          simpa using (hasDerivAt_pow (𝕜 := ℝ) 2 y).sub_const 2
        exact hs.deriv
      have hdA : deriv A y = a * (2 * y) := by
        have hdf := ((hF.differentiable (by simp)) y).hasDerivAt
        change deriv (fun t => a * F t) y = a * (2 * y)
        rw [(hdf.const_mul a).deriv, hdF]
      dsimp only [gDiff, fF, fH, A]
      rw [hF_eq y hy.le, hdA]
      ring_nf
    change |gDiff y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y| ≤ _
    rw [hzero, zero_mul, abs_zero]
    positivity
  · push Not at hy
    have hL2_y2 : L ^ 2 ≤ y ^ 2 := by
      calc L ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (by linarith) hy 2
        _ = y ^ 2 := sq_abs y
    have hrexp_L : Real.exp (-(1 / 4 : ℝ) * y ^ 2) ≤
        Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 8 : ℝ) * y ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hrexp_316 : Real.exp (-(3 / 16 : ℝ) * y ^ 2) ≤
        Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 16 : ℝ) * y ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hy32 : y ^ 2 + 2 ≤ 32 * Real.exp (y ^ 2 / 32) := by
      have := Real.add_one_le_exp (y ^ 2 / 32)
      linarith
    have hAy : |A y| ≤ C_F * |a| * (1 + L) ^ 2 := by
      dsimp only [A]; rw [abs_mul]
      calc |a| * |F y| ≤ |a| * (C_F * (1 + L) ^ 2) :=
            mul_le_mul_of_nonneg_left (hF_bd y).1 (abs_nonneg a)
        _ = C_F * |a| * (1 + L) ^ 2 := by ring
    have hdAy : |deriv A y| ≤ C_F * |a| * (1 + L) ^ 2 := by
      have hd : deriv A y = a * deriv F y := by
        have hdf := ((hF.differentiable (by simp)) y).hasDerivAt
        change deriv (fun t => a * F t) y = a * deriv F y
        exact (hdf.const_mul a).deriv
      rw [hd, abs_mul]
      have h1L : 1 + L ≤ (1 + L) ^ 2 := by nlinarith
      calc |a| * |deriv F y| ≤ |a| * (C_F * (1 + L)) :=
            mul_le_mul_of_nonneg_left (hF_bd y).2 (abs_nonneg a)
        _ ≤ |a| * (C_F * (1 + L) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1L hCF) (abs_nonneg a)
        _ = C_F * |a| * (1 + L) ^ 2 := by ring
    have hAy_le1 : |A y| ≤ 1 := by linarith
    have hdAy_le1 : |deriv A y| ≤ 1 := by linarith
    have hfF_bd : |fF y - 1| ≤ 5 * C_F * |a| * (1 + L) ^ 2 := by
      have he1 : |Real.exp (-A y) - 1| ≤ 3 * |A y| := by
        have h1 := sec08_abs_exp_sub_one_le (-A y)
        rw [abs_neg] at h1
        have hexp1 : Real.exp |A y| ≤ 3 :=
          le_trans (Real.exp_le_exp.mpr hAy_le1) (by linarith [Real.exp_one_lt_d9])
        calc |Real.exp (-A y) - 1| ≤ |A y| * Real.exp |A y| := h1
          _ ≤ |A y| * 3 := mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
          _ = 3 * |A y| := by ring
      have hd2 : deriv A y ^ 2 ≤ |deriv A y| := by
        rw [← sq_abs (deriv A y), sq]
        exact mul_le_of_le_one_right (abs_nonneg _) hdAy_le1
      have htri : |fF y - 1| ≤ |Real.exp (-A y) - 1| + |A y| + (1 / 2 : ℝ) * deriv A y ^ 2 := by
        dsimp only [fF]
        have h1 := abs_add_le (Real.exp (-A y) - 1 + A y) (-(1 / 2 : ℝ) * deriv A y ^ 2)
        have h2 := abs_add_le (Real.exp (-A y) - 1) (A y)
        have h3 : |-(1 / 2 : ℝ) * deriv A y ^ 2| = (1 / 2 : ℝ) * deriv A y ^ 2 := by
          rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (sq_nonneg _)]
        have h4 : Real.exp (-A y) + A y - (1 / 2 : ℝ) * deriv A y ^ 2 - 1 =
            (Real.exp (-A y) - 1 + A y) + (-(1 / 2 : ℝ) * deriv A y ^ 2) := by ring
        rw [h4]
        linarith
      have hnn : 0 ≤ C_F * |a| * (1 + L) ^ 2 :=
        mul_nonneg (mul_nonneg hCF (abs_nonneg a)) (by positivity)
      linarith
    have hfF_dens : |fF y - 1| * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y ≤
        (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (5 * C_F) *
          (|a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) * Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by
      rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]
      have hexp_18_32 : Real.exp (-(1 / 8 : ℝ) * y ^ 2) ≤ Real.exp (-(1 / 32 : ℝ) * y ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
      have hdens_le : (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) ≤
          (4 * Real.pi) ^ (-(1 : ℝ) / 2) *
            (Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 32 : ℝ) * y ^ 2)) :=
        mul_le_mul_of_nonneg_left (le_trans hrexp_L
          (mul_le_mul_of_nonneg_left hexp_18_32 (Real.exp_pos _).le)) (by positivity)
      have hr1 := mul_le_mul hfF_bd hdens_le (by positivity) (by positivity)
      calc |fF y - 1| * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2))
          ≤ 5 * C_F * |a| * (1 + L) ^ 2 * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) *
              (Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 32 : ℝ) * y ^ 2))) := hr1
        _ = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (5 * C_F) *
              (|a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) *
              Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by ring
    have hH_le : |sec08H y| ≤ y ^ 2 + 2 := by
      unfold sec08H
      have := abs_sub (y ^ 2) 2
      rwa [abs_of_nonneg (sq_nonneg y), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this
    have hexp_sub : |Real.exp (-a * sec08H y) - 1| *
          DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y ≤
        (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 96 * |a| *
          Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by
      have haH_le : |a * sec08H y| ≤ (1 / 16 : ℝ) * y ^ 2 + 1 / 8 := by
        rw [abs_mul]
        calc |a| * |sec08H y| ≤ (1 / 16 : ℝ) * (y ^ 2 + 2) :=
              mul_le_mul ha_le16 hH_le (abs_nonneg _) (by norm_num)
          _ = (1 / 16 : ℝ) * y ^ 2 + 1 / 8 := by ring
      have he1 := sec08_abs_exp_sub_one_le (-a * sec08H y)
      rw [abs_mul, abs_neg] at he1
      have hexp_aH : Real.exp (|a| * |sec08H y|) ≤ 3 * Real.exp ((1 / 16 : ℝ) * y ^ 2) := by
        have h3 : Real.exp (1 / 8 : ℝ) ≤ 3 :=
          le_trans (Real.exp_le_exp.mpr (by norm_num : (1 / 8 : ℝ) ≤ 1))
            (by linarith [Real.exp_one_lt_d9])
        calc Real.exp (|a| * |sec08H y|) ≤ Real.exp ((1 / 16 : ℝ) * y ^ 2 + 1 / 8) :=
              Real.exp_le_exp.mpr (by rw [← abs_mul]; exact haH_le)
          _ = Real.exp (1 / 8 : ℝ) * Real.exp ((1 / 16 : ℝ) * y ^ 2) := by
              rw [add_comm, Real.exp_add]
          _ ≤ 3 * Real.exp ((1 / 16 : ℝ) * y ^ 2) :=
              mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      have hbd_e : |Real.exp (-a * sec08H y) - 1| ≤
          3 * |a| * (y ^ 2 + 2) * Real.exp ((1 / 16 : ℝ) * y ^ 2) := by
        calc |Real.exp (-a * sec08H y) - 1| ≤
              |a| * |sec08H y| * Real.exp (|a| * |sec08H y|) := he1
          _ ≤ |a| * (y ^ 2 + 2) * (3 * Real.exp ((1 / 16 : ℝ) * y ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hH_le (abs_nonneg a)) hexp_aH
                (Real.exp_pos _).le (by positivity)
          _ = 3 * |a| * (y ^ 2 + 2) * Real.exp ((1 / 16 : ℝ) * y ^ 2) := by ring
      rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]
      have hprod_exp : Real.exp ((1 / 16 : ℝ) * y ^ 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) =
          Real.exp (-(3 / 16 : ℝ) * y ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hprod_exp2 : (y ^ 2 + 2) * Real.exp (-(1 / 16 : ℝ) * y ^ 2) ≤
          32 * Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_right hy32 (Real.exp_pos (-(1 / 16 : ℝ) * y ^ 2)).le
        have h2 : Real.exp (y ^ 2 / 32) * Real.exp (-(1 / 16 : ℝ) * y ^ 2) =
            Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith [show 32 * Real.exp (y ^ 2 / 32) * Real.exp (-(1 / 16 : ℝ) * y ^ 2) =
          32 * Real.exp (-(1 / 32 : ℝ) * y ^ 2) by rw [mul_assoc, h2]]
      calc |Real.exp (-a * sec08H y) - 1| *
            ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2))
          ≤ (3 * |a| * (y ^ 2 + 2) * Real.exp ((1 / 16 : ℝ) * y ^ 2)) *
              ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2)) :=
            mul_le_mul_of_nonneg_right hbd_e (by positivity)
        _ = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 3 * |a| * (y ^ 2 + 2) *
              Real.exp (-(3 / 16 : ℝ) * y ^ 2) := by
            rw [← hprod_exp]; ring
        _ ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 3 * |a| * (y ^ 2 + 2) *
              (Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 16 : ℝ) * y ^ 2)) :=
            mul_le_mul_of_nonneg_left hrexp_316 (by positivity)
        _ = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 3 * |a| * Real.exp (-L ^ 2 / 8) *
              ((y ^ 2 + 2) * Real.exp (-(1 / 16 : ℝ) * y ^ 2)) := by ring
        _ ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 3 * |a| * Real.exp (-L ^ 2 / 8) *
              (32 * Real.exp (-(1 / 32 : ℝ) * y ^ 2)) :=
            mul_le_mul_of_nonneg_left hprod_exp2 (by positivity)
        _ = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 96 * |a| *
              Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by ring
    have hlin_sub : |a * sec08H y - 2 * a ^ 2 * y ^ 2| *
          DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y ≤
        (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 36 * |a| *
          Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by
      have hpoly : |a * sec08H y - 2 * a ^ 2 * y ^ 2| ≤ (9 / 8 : ℝ) * |a| * (y ^ 2 + 2) := by
        have h2a2 : 2 * a ^ 2 ≤ (1 / 8 : ℝ) * |a| := by
          rw [← sq_abs a, sq]
          linarith [mul_le_mul_of_nonneg_right ha_le16 (abs_nonneg a)]
        have hsqy : 2 * a ^ 2 * y ^ 2 ≤ (1 / 8 : ℝ) * |a| * y ^ 2 :=
          mul_le_mul_of_nonneg_right h2a2 (sq_nonneg y)
        have htri := abs_sub (a * sec08H y) (2 * a ^ 2 * y ^ 2)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * a ^ 2 * y ^ 2)] at htri
        have h1 := mul_le_mul_of_nonneg_left hH_le (abs_nonneg a)
        have h2 : |a| * (y ^ 2 + 2) + (1 / 8 : ℝ) * |a| * y ^ 2 ≤
            (9 / 8 : ℝ) * |a| * (y ^ 2 + 2) := by
          nlinarith [abs_nonneg a]
        linarith
      rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]
      have hprod_exp2 : (y ^ 2 + 2) * Real.exp (-(1 / 8 : ℝ) * y ^ 2) ≤
          32 * Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_right hy32 (Real.exp_pos (-(1 / 8 : ℝ) * y ^ 2)).le
        have h2 : Real.exp (y ^ 2 / 32) * Real.exp (-(1 / 8 : ℝ) * y ^ 2) ≤
            Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
        calc (y ^ 2 + 2) * Real.exp (-(1 / 8 : ℝ) * y ^ 2)
            ≤ 32 * (Real.exp (y ^ 2 / 32) * Real.exp (-(1 / 8 : ℝ) * y ^ 2)) := by linarith
          _ ≤ 32 * Real.exp (-(1 / 32 : ℝ) * y ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (by norm_num)
      calc |a * sec08H y - 2 * a ^ 2 * y ^ 2| *
            ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2))
          ≤ ((9 / 8 : ℝ) * |a| * (y ^ 2 + 2)) * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) *
              (Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 8 : ℝ) * y ^ 2))) :=
            mul_le_mul hpoly (mul_le_mul_of_nonneg_left hrexp_L (by positivity))
              (by positivity) (by positivity)
        _ = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (9 / 8 : ℝ) * |a| * Real.exp (-L ^ 2 / 8) *
              ((y ^ 2 + 2) * Real.exp (-(1 / 8 : ℝ) * y ^ 2)) := by ring
        _ ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (9 / 8 : ℝ) * |a| * Real.exp (-L ^ 2 / 8) *
              (32 * Real.exp (-(1 / 32 : ℝ) * y ^ 2)) :=
            mul_le_mul_of_nonneg_left hprod_exp2 (by positivity)
        _ = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 36 * |a| *
              Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by ring
    have hfH_dens : |fH y - 1| * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y ≤
        (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 132 *
          (|a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) * Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by
      have h1L2 : 1 ≤ (1 + L) ^ 2 := by nlinarith
      have htri : |fH y - 1| ≤ |Real.exp (-a * sec08H y) - 1| +
          |a * sec08H y - 2 * a ^ 2 * y ^ 2| := by
        dsimp only [fH]
        have h1 := abs_add_le (Real.exp (-a * sec08H y) - 1) (a * sec08H y - 2 * a ^ 2 * y ^ 2)
        convert h1 using 2; ring
      have h96_36 : |fH y - 1| * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y ≤
          (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 132 * |a| *
            Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by
        calc |fH y - 1| * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y
            ≤ (|Real.exp (-a * sec08H y) - 1| + |a * sec08H y - 2 * a ^ 2 * y ^ 2|) *
                DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y :=
              mul_le_mul_of_nonneg_right htri hdens_nn
          _ = |Real.exp (-a * sec08H y) - 1| *
                  DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y +
                |a * sec08H y - 2 * a ^ 2 * y ^ 2| *
                  DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by ring
          _ ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 132 * |a| *
                Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by linarith
      calc |fH y - 1| * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y
          ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 132 * |a| *
              Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 32 : ℝ) * y ^ 2) := h96_36
        _ ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 132 * (|a| * (1 + L) ^ 2 *
              Real.exp (-L ^ 2 / 8)) * Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by
            have hsc : (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 132 * |a| *
                Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 32 : ℝ) * y ^ 2) ≤
                ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * 132 * |a| *
                Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 32 : ℝ) * y ^ 2)) * (1 + L) ^ 2 :=
              le_mul_of_one_le_right (by positivity) h1L2
            linarith [show ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * 132 * |a| *
                Real.exp (-L ^ 2 / 8) * Real.exp (-(1 / 32 : ℝ) * y ^ 2)) * (1 + L) ^ 2 =
                (4 * Real.pi) ^ (-(1 : ℝ) / 2) * 132 * (|a| * (1 + L) ^ 2 *
                Real.exp (-L ^ 2 / 8)) * Real.exp (-(1 / 32 : ℝ) * y ^ 2) by ring]
    have hgtri : |gDiff y| ≤ |fF y - 1| + |fH y - 1| := by
      dsimp only [gDiff]
      have := abs_sub (fF y - 1) (fH y - 1)
      convert this using 2; ring
    change |gDiff y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y| ≤ _
    rw [abs_mul, abs_of_nonneg hdens_nn]
    exact le_trans (mul_le_mul_of_nonneg_right hgtri hdens_nn) (by
      rw [add_mul]
      exact le_trans (add_le_add hfF_dens hfH_dens) (le_of_eq (by ring)))

/-- Cutoff axial `lem:cubic-taylor` (`paper/generic-type-i.tex:3859-3886`):
if `F` is smooth, equals `H(x) = x^2 - 2` on `|x| ≤ L` (`1 ≤ L`), vanishes outside `|x| ≤ L+1`,
and satisfies `|F x| ≤ C_F (1 + L)^2`, `|F' x| ≤ C_F (1 + L)`, then for
`|a| ≤ 1 / (16 * max C_F 1 * (1 + L)^2)` the quotient-normalized warped path satisfies
`|θ - W_quot(g_{aF}, f_{c,aF,0}) - (32/3) a^3| ≤ C * (a^4 + |a| (1 + L)^2 e^{-L^2/8})`. -/
theorem lem_cubic_taylor_quotient_axial (Gq : CylDeckGroup.{u}) {L C_F : ℝ}
    (hL : 1 ≤ L) (hCF : 0 ≤ C_F) (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hF_eq : ∀ x : ℝ, |x| ≤ L → F x = sec08H x)
    (hF_supp : ∀ x : ℝ, L + 1 ≤ |x| → F x = 0)
    (hF_bd : ∀ x : ℝ, |F x| ≤ C_F * (1 + L) ^ 2 ∧ |deriv F x| ≤ C_F * (1 + L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, |a| ≤ 1 / (16 * max C_F 1 * (1 + L) ^ 2) →
      modelMassQuot Gq (axialMet (fun x => a * F x) (hF.const_smul a))
        (axialPot Gq.c (fun x => a * F x) (fun _ => 0)) = 1 ∧
      |Gq.theta -
          modelWQuot Gq (axialMet (fun x => a * F x) (hF.const_smul a))
            (axialPot Gq.c (fun x => a * F x) (fun _ => 0)) -
          (32 / 3 : ℝ) * a ^ 3| ≤
        C * (a ^ 4 + |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) := by
  obtain ⟨C_cub, hC_cub, h_cub⟩ := cubicTaylorFixed_model_path Gq
  let C1 : ℝ := max C_F 1
  have hC1_ge1 : 1 ≤ C1 := le_max_right _ _
  have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one hC1_ge1
  let I0 : ℝ := ∫ x : ℝ, Real.exp (-(1 / 32 : ℝ) * x ^ 2)
  have hI0_int : Integrable (fun x : ℝ => Real.exp (-(1 / 32 : ℝ) * x ^ 2))
      (volume : Measure ℝ) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 32)
  have hI0_nn : 0 ≤ I0 := integral_nonneg (fun _ => (Real.exp_pos _).le)
  let K_cut : ℝ := (4 * Real.pi) ^ (-(1 : ℝ) / 2) * I0 * (5 * C_F + 132)
  let C : ℝ := max C_cub (max K_cut 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨C, hC_pos, fun a ha => ?_⟩
  let A : ℝ → ℝ := fun x => a * F x
  have hA : ContDiff ℝ ∞ A := hF.const_smul a
  have hR : 0 < L + 1 := by positivity
  have hA_supp : ∀ x : ℝ, L + 1 ≤ |x| → A x = 0 := fun x hx => by
    dsimp only [A]; rw [hF_supp x hx, mul_zero]
  have hq : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  have hq_supp : ∀ x : ℝ, L + 1 ≤ |x| → (0 : ℝ) = 0 := fun _ _ => rfl
  have hmass : modelMassQuot Gq (axialMet A hA) (axialPot Gq.c A (fun _ => 0)) = 1 := by
    rw [modelMassQuot_axialMet Gq A (fun _ => 0) hA hq hR hq_supp]
    simpa only [neg_zero, Real.exp_zero] using integral_cylMeasure_one
  refine ⟨hmass, ?_⟩
  have ha_le16 : |a| ≤ 1 / 16 := by
    have h1 : 1 ≤ max C_F 1 := le_max_right _ _
    have h2 : 4 ≤ (1 + L) ^ 2 := by nlinarith
    have h3 : 16 ≤ 16 * max C_F 1 * (1 + L) ^ 2 := by nlinarith
    exact le_trans ha (one_div_le_one_div_of_le (by norm_num) h3)
  have ha_le8 : |a| ≤ 1 / 8 := by linarith
  have ha_gt : -(1 / 4 : ℝ) < a := by linarith [(abs_le.mp ha_le8).1]
  have hW_id := modelWQuot_axialMet_eq Gq A (fun _ => 0) hA hq hR hA_supp hq_supp
  rw [hmass, mul_one] at hW_id
  have hW_pMet := modelWQuot_pMet Gq a ha_gt
  have h_cub_a := h_cub a ha_le8
  rw [hW_pMet] at h_cub_a
  let fF : ℝ → ℝ := fun x => Real.exp (-A x) + A x - (1 / 2 : ℝ) * deriv A x ^ 2
  let fH : ℝ → ℝ := fun x => Real.exp (-a * sec08H x) + a * sec08H x - 2 * a ^ 2 * x ^ 2
  let gDiff : ℝ → ℝ := fun x => fF x - fH x
  obtain ⟨hfF_cyl, hfF_1D, hfF_eq⟩ := sec08_fF_cyl_and_1D (by linarith : 0 ≤ L) A hA hA_supp
  obtain ⟨hfH_cyl, hfH_1D, hfH_eq⟩ := sec08_fH_cyl_and_1D ha_gt
  have hW_fF : modelWQuot Gq (axialMet A hA) (axialPot Gq.c A (fun _ => 0)) - (Gq.c - 2) =
      ∫ p : Sec07CylModel, fF p.2 ∂cylMeasure := by
    simpa only [fF, neg_zero, Real.exp_zero, one_mul, add_zero, deriv_const', ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hW_id
  have hW_fH : modelPathWQuot Gq.c a - (Gq.c - 2) =
      ∫ p : Sec07CylModel, fH p.2 ∂cylMeasure := by
    unfold modelPathWQuot modelPathJ; simp only [fH, neg_mul]; ring
  have hdiff_eq : modelWQuot Gq (axialMet A hA) (axialPot Gq.c A (fun _ => 0)) -
      modelPathWQuot Gq.c a =
      ∫ y : ℝ, gDiff y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
    have hfun_cyl : (fun p : Sec07CylModel => gDiff p.2) = fun p => fF p.2 - fH p.2 := rfl
    have hfun_1D : (fun y : ℝ =>
          gDiff y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) =
        fun y : ℝ => fF y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y -
          fH y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
      funext y; dsimp only [gDiff]; ring
    calc modelWQuot Gq (axialMet A hA) (axialPot Gq.c A (fun _ => 0)) - modelPathWQuot Gq.c a
        = (∫ p : Sec07CylModel, fF p.2 ∂cylMeasure) -
            (∫ p : Sec07CylModel, fH p.2 ∂cylMeasure) := by linarith
      _ = (∫ y : ℝ, fF y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) -
            (∫ y : ℝ, fH y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y) := by
          rw [hfF_eq, hfH_eq]
      _ = ∫ y : ℝ, gDiff y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y := by
          rw [← integral_sub hfF_1D hfH_1D, hfun_1D]
  let M_tail : ℝ := (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (5 * C_F + 132) *
    (|a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8))
  have hpt_bd : ∀ y : ℝ, |gDiff y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y| ≤
      M_tail * Real.exp (-(1 / 32 : ℝ) * y ^ 2) := fun y => by
    simpa only [gDiff, fF, fH, A, neg_mul, M_tail] using
      sec08_gDiff_tail_pt_bd hL hCF ha F hF hF_eq hF_bd y
  have hint_g : Integrable (fun y : ℝ =>
        gDiff y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y)
      (volume : Measure ℝ) := hfF_1D.sub hfH_1D |>.congr (Filter.Eventually.of_forall fun y => by
    dsimp only [Pi.sub_apply, gDiff]; ring)
  have hnorm : |∫ y : ℝ, gDiff y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y| ≤
      ∫ y : ℝ, ‖gDiff y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  have hint_norm : (∫ y : ℝ,
        ‖gDiff y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y‖) ≤ M_tail * I0 := by
    have hm : (∫ y : ℝ, ‖gDiff y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y‖) ≤
        ∫ y : ℝ, M_tail * Real.exp (-(1 / 32 : ℝ) * y ^ 2) := by
      refine integral_mono hint_g.norm (hI0_int.const_mul M_tail) fun y => ?_
      rw [Real.norm_eq_abs]; exact hpt_bd y
    rwa [integral_const_mul] at hm
  have hgDiff_bd : |modelWQuot Gq (axialMet A hA) (axialPot Gq.c A (fun _ => 0)) -
      modelPathWQuot Gq.c a| ≤ K_cut * (|a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) := by
    rw [hdiff_eq]
    calc |∫ y : ℝ, gDiff y * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity y|
        ≤ M_tail * I0 := le_trans hnorm hint_norm
      _ = K_cut * (|a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) := by
          dsimp only [M_tail, K_cut]; ring
  have hfinal_tri : |Gq.theta - modelWQuot Gq (axialMet A hA) (axialPot Gq.c A (fun _ => 0)) -
        (32 / 3 : ℝ) * a ^ 3| ≤
      |Gq.theta - modelPathWQuot Gq.c a - (32 / 3 : ℝ) * a ^ 3| +
        |modelWQuot Gq (axialMet A hA) (axialPot Gq.c A (fun _ => 0)) -
          modelPathWQuot Gq.c a| := by
    have h1 := abs_sub (Gq.theta - modelPathWQuot Gq.c a - (32 / 3 : ℝ) * a ^ 3)
      (modelWQuot Gq (axialMet A hA) (axialPot Gq.c A (fun _ => 0)) - modelPathWQuot Gq.c a)
    convert h1 using 2; ring
  have hC_cub_le : C_cub * |a| ^ 4 ≤ C * a ^ 4 := by
    rw [show |a| ^ 4 = a ^ 4 by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hK_cut_le : K_cut * (|a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) ≤
      C * (|a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) :=
    mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (by positivity)
  calc |Gq.theta - modelWQuot Gq (axialMet A hA) (axialPot Gq.c A (fun _ => 0)) -
          (32 / 3 : ℝ) * a ^ 3|
      ≤ C_cub * |a| ^ 4 + K_cut * (|a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) :=
        le_trans hfinal_tri (add_le_add h_cub_a hgDiff_bd)
    _ ≤ C * a ^ 4 + C * (|a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) :=
        add_le_add hC_cub_le hK_cut_le
    _ = C * (a ^ 4 + |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) := by ring


/-! ## Step 1B: Quotient-to-cover reduction, 2nd-inequality derivation, and general axial Taylor -/

private lemma sec08_exp_neg_c_eq (Gq : CylDeckGroup.{u}) :
    Real.exp (-Gq.c) = (Nat.card Gq.Γ : ℝ) / 2 := by
  have hcard : (Nat.card Gq.Γ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Gq.Γ)).ne'
  have hpos : 0 < (Nat.card Gq.Γ : ℝ) := by
    exact_mod_cast Nat.card_pos (α := Gq.Γ)
  have h2 := two_exp_neg_c Gq
  linarith

private lemma sec08_abs_theta_sub_one_le (Gq : CylDeckGroup.{u}) :
    |Gq.theta - 1| ≤ 2 := by
  unfold CylDeckGroup.theta CylDeckGroup.c
  rcases Gq.card_eq with h1 | h2
  · rw [h1]; norm_num
    have hlo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hhi : Real.log 2 < 2 := by
      calc Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
        _ < 2 := by norm_num
    rw [abs_le]; constructor <;> linarith
  · rw [h2]; norm_num

/-- Unconditional quotient-to-cover identity for `modelMassQuot`: shifting `F` by `c = Gq.c`
absorbs `1 / |Γ|` into `exp(-c) / |Γ| = 1 / 2`. -/
theorem sec08_modelMassQuot_sub_const (Gq : CylDeckGroup.{u})
    (G : SmoothRiemannianMetric CylModelI Sec07CylModel) (F : Sec07CylModel → ℝ) :
    modelMassQuot Gq G F = modelMass G (fun p => F p - Gq.c) / 2 := by
  unfold modelMassQuot modelMass
  have hcard : (Nat.card Gq.Γ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Gq.Γ)).ne'
  have hfn : (fun p : Sec07CylModel => Real.exp (-F p)) =
      fun p : Sec07CylModel => Real.exp (-Gq.c) * Real.exp (-(F p - Gq.c)) := by
    funext p
    rw [← Real.exp_add]
    congr 1; ring
  rw [hfn, integral_const_mul, sec08_exp_neg_c_eq Gq]
  field_simp [hcard]

private lemma sec08_gradientFun_sub_const
    (G : SmoothRiemannianMetric CylModelI Sec07CylModel) (F : Sec07CylModel → ℝ)
    (hF : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ F) (c : ℝ) (p : Sec07CylModel) :
    gradientFun (I := CylModelI) (M := Sec07CylModel) G (fun q => F q - c) p =
      gradientFun (I := CylModelI) (M := Sec07CylModel) G F p := by
  unfold gradientFun
  congr 1
  have hFm : MDifferentiableAt CylModelI 𝓘(ℝ, ℝ) F p :=
    (hF.contMDiffAt).mdifferentiableAt (by simp)
  have hcm : MDifferentiableAt CylModelI 𝓘(ℝ, ℝ) (fun _ : Sec07CylModel => c) p :=
    mdifferentiableAt_const (I := CylModelI) (I' := 𝓘(ℝ, ℝ))
  have h1 : mfderiv CylModelI 𝓘(ℝ, ℝ) (fun q => F q - c) p =
      mfderiv CylModelI 𝓘(ℝ, ℝ) F p := by
    have hsub : (fun q => F q - c) = F - fun _ => c := rfl
    rw [hsub, mfderiv_sub hFm hcm, mfderiv_const (I := CylModelI) (I' := 𝓘(ℝ, ℝ))]
    exact sub_zero _
  exact congrArg ContinuousLinearMap.toLinearMap h1

/-- Unconditional quotient-to-cover identity for `modelWQuot`: under integrability of the
shifted `W`-bracket against `perelmanWeightedMeasure`,
`modelWQuot Gq G F = modelW G (F - Gq.c) / 2 + Gq.c * modelMassQuot Gq G F`. -/
theorem sec08_modelWQuot_sub_const (Gq : CylDeckGroup.{u})
    (G : SmoothRiemannianMetric CylModelI Sec07CylModel) (F : Sec07CylModel → ℝ)
    (hF : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ F)
    (hInt : Integrable (fun p : Sec07CylModel =>
        1 * ((G.inner p) (gradientFun (I := CylModelI) G (fun q => F q - Gq.c) p)
            (gradientFun (I := CylModelI) G (fun q => F q - Gq.c) p) +
          metricScalarAt (I := CylModelI) G p) + (F p - Gq.c) -
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ))
      (perelmanWeightedMeasure (riemannianVolumeMeasure CylModelI Sec07CylModel G)
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) 1 (fun q => F q - Gq.c)))
    (hMassInt : Integrable (fun _ : Sec07CylModel => (1 : ℝ))
      (perelmanWeightedMeasure (riemannianVolumeMeasure CylModelI Sec07CylModel G)
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) 1 (fun q => F q - Gq.c))) :
    modelWQuot Gq G F =
      modelW G (fun q => F q - Gq.c) / 2 + Gq.c * modelMassQuot Gq G F := by
  let n := Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)
  let vol := riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) G
  let F0 : Sec07CylModel → ℝ := fun q => F q - Gq.c
  have hmeas_F0 : Measurable (fun p : Sec07CylModel => ENNReal.ofReal (perelmanDensity n 1 F0 p)) :=
    ((ENNReal.measurable_ofReal).comp (by
      unfold perelmanDensity
      exact measurable_const.mul (Continuous.measurable (Real.continuous_exp.comp
        (hF.continuous.sub continuous_const).neg))))
  have hdens_eq : perelmanWeightedMeasure vol n 1 F =
      ENNReal.ofReal (Real.exp (-Gq.c)) • perelmanWeightedMeasure vol n 1 F0 := by
    unfold perelmanWeightedMeasure
    rw [← withDensity_smul _ hmeas_F0]
    congr 1
    funext p
    have hpe : perelmanDensity n 1 F p = Real.exp (-Gq.c) * perelmanDensity n 1 F0 p := by
      unfold perelmanDensity F0
      rw [show -(F p) = -Gq.c + -(F p - Gq.c) by ring, Real.exp_add]
      ring
    rw [hpe, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rfl
  have hW_F : modelW G F = Real.exp (-Gq.c) *
      (modelW G F0 + Gq.c * modelMass G F0) := by
    unfold modelW
    rw [bamlerWFunctional_eq_bamler_integral, bamlerWFunctional_eq_bamler_integral,
      hdens_eq, integral_smul_measure]
    have htoReal : (ENNReal.ofReal (Real.exp (-Gq.c))).toReal = Real.exp (-Gq.c) :=
      ENNReal.toReal_ofReal (Real.exp_pos _).le
    rw [htoReal, smul_eq_mul]
    congr 1
    have hbr_eq : (fun p : Sec07CylModel =>
        1 * ((G.inner p) (gradientFun (I := CylModelI) G F p)
            (gradientFun (I := CylModelI) G F p) +
          metricScalarAt (I := CylModelI) G p) + F p - (n : ℝ)) =
        fun p =>
          (1 * ((G.inner p) (gradientFun (I := CylModelI) G F0 p)
              (gradientFun (I := CylModelI) G F0 p) +
            metricScalarAt (I := CylModelI) G p) + F0 p - (n : ℝ)) + Gq.c := by
      funext p
      rw [sec08_gradientFun_sub_const G F hF Gq.c p]
      dsimp only [F0]; ring
    have hCInt : Integrable (fun _ : Sec07CylModel => Gq.c)
        (perelmanWeightedMeasure vol n 1 F0) :=
      (hMassInt.const_mul Gq.c).congr (Filter.Eventually.of_forall fun _ => by simp)
    rw [hbr_eq, integral_add hInt hCInt]
    congr 1
    rw [integral_const, Measure.real_def]
    unfold perelmanWeightedMeasure modelMass
    have hdim : n = 3 := by dsimp only [n]; simp
    have hdim_simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
    have hdens_meas : Measurable (fun p : Sec07CylModel =>
        ENNReal.ofReal (perelmanDensity 3 1 F0 p)) := by simpa only [hdim] using hmeas_F0
    rw [hdim_simp, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hexp_nn : ∀ p : Sec07CylModel, 0 ≤ Real.exp (-F0 p) := fun p => (Real.exp_pos _).le
    have hpd_eq : ∀ p : Sec07CylModel,
        ENNReal.ofReal (perelmanDensity 3 1 F0 p) =
          ENNReal.ofReal ((4 * Real.pi) ^ (-(3 / 2 : ℝ))) *
            ENNReal.ofReal (Real.exp (-F0 p)) := by
      intro p
      unfold perelmanDensity perelmanDensityPrefactor
      rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (4 * Real.pi) ^ (-(3 / 2 : ℝ)))]
      simp only [mul_one, Nat.cast_ofNat, neg_div]
      rfl
    have hpd_eq' : ∀ p : Sec07CylModel,
        ENNReal.ofReal (perelmanDensity 3 1 (fun q => F q - Gq.c) p) =
          ENNReal.ofReal ((4 * Real.pi) ^ (-(3 / 2 : ℝ))) *
            ENNReal.ofReal (Real.exp (-F0 p)) := hpd_eq
    simp_rw [hpd_eq']
    have hm_exp : Measurable (fun a : Sec07CylModel => ENNReal.ofReal (Real.exp (-F0 a))) :=
      (ENNReal.measurable_ofReal).comp
        (Real.continuous_exp.comp (hF.continuous.sub continuous_const).neg).measurable
    rw [lintegral_const_mul _ hm_exp]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hF0_int : Integrable (fun p : Sec07CylModel => Real.exp (-F0 p)) vol := by
      have hne_top : (∫⁻ p : Sec07CylModel, ENNReal.ofReal (Real.exp (-F0 p)) ∂vol) ≠ ⊤ := by
        have hfin_inst := (integrable_const_iff.mp hMassInt).resolve_left one_ne_zero
        have hfin : (perelmanWeightedMeasure vol n 1 F0) Set.univ < ⊤ :=
          @measure_lt_top _ _ _ hfin_inst Set.univ
        unfold perelmanWeightedMeasure at hfin
        rw [hdim, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hfin
        simp_rw [hpd_eq] at hfin
        rw [lintegral_const_mul _ hm_exp] at hfin
        rcases ENNReal.mul_lt_top_iff.mp hfin with ⟨_, hne⟩ | h0 | h0
        · exact hne.ne
        · exact absurd h0 (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        · rw [h0]; exact ENNReal.zero_ne_top
      have h_int := integrable_toReal_of_lintegral_ne_top hm_exp.aemeasurable hne_top
      exact h_int.congr (Filter.Eventually.of_forall fun p => ENNReal.toReal_ofReal (hexp_nn p))
    rw [← ofReal_integral_eq_lintegral_ofReal hF0_int (Filter.Eventually.of_forall hexp_nn),
      ENNReal.toReal_ofReal (integral_nonneg hexp_nn)]
    dsimp only [smul_eq_mul]; ring
  unfold modelWQuot
  rw [hW_F, sec08_exp_neg_c_eq Gq, sec08_modelMassQuot_sub_const Gq G F]
  have hcard : (Nat.card Gq.Γ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Gq.Γ)).ne'
  field_simp [hcard]
  ring

/-- Exact cover identity for `Θ - W_quot + (Θ - 1) (V_quot - 1)`: all quotient and `c_Γ`
shifts cancel identically against `1 - W(G, F-c)/2 - V(G, F-c)`. -/
theorem sec08_modelJQuot_eq_cover (Gq : CylDeckGroup.{u})
    (G : SmoothRiemannianMetric CylModelI Sec07CylModel) (F : Sec07CylModel → ℝ)
    (hF : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ F)
    (hInt : Integrable (fun p : Sec07CylModel =>
        1 * ((G.inner p) (gradientFun (I := CylModelI) G (fun q => F q - Gq.c) p)
            (gradientFun (I := CylModelI) G (fun q => F q - Gq.c) p) +
          metricScalarAt (I := CylModelI) G p) + (F p - Gq.c) -
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ))
      (perelmanWeightedMeasure (riemannianVolumeMeasure CylModelI Sec07CylModel G)
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) 1 (fun q => F q - Gq.c)))
    (hMassInt : Integrable (fun _ : Sec07CylModel => (1 : ℝ))
      (perelmanWeightedMeasure (riemannianVolumeMeasure CylModelI Sec07CylModel G)
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) 1 (fun q => F q - Gq.c))) :
    Gq.theta - modelWQuot Gq G F + (Gq.theta - 1) * (modelMassQuot Gq G F - 1) =
      1 - modelW G (fun q => F q - Gq.c) / 2 - modelMass G (fun q => F q - Gq.c) := by
  rw [sec08_modelWQuot_sub_const Gq G F hF hInt hMassInt, sec08_modelMassQuot_sub_const Gq G F]
  unfold CylDeckGroup.theta
  ring

/-- Unconditional derivation of the second inequality of `LemCubicTaylorStatementFixed` from the
first via triangle inequality and `|Θ - 1| ≤ 2`. -/
theorem sec08_cubicTaylorFixed_second_of_first (Gq : CylDeckGroup.{u})
    {W_quot V_quot a err : ℝ}
    (hfirst : |Gq.theta - W_quot + (Gq.theta - 1) * (V_quot - 1) - (32 / 3 : ℝ) * a ^ 3| ≤ err)
    {C : ℝ} (hC : 2 ≤ C) (W : ℝ) :
    |Gq.theta - W - (32 / 3 : ℝ) * a ^ 3| ≤
      err + C * |V_quot - 1| + |W - W_quot| := by
  have hth : |Gq.theta - 1| ≤ C := le_trans (sec08_abs_theta_sub_one_le Gq) hC
  have h1 : Gq.theta - W - (32 / 3 : ℝ) * a ^ 3 =
      (Gq.theta - W_quot + (Gq.theta - 1) * (V_quot - 1) - (32 / 3 : ℝ) * a ^ 3) -
        (Gq.theta - 1) * (V_quot - 1) - (W - W_quot) := by ring
  rw [h1]
  have htri := abs_sub ((Gq.theta - W_quot + (Gq.theta - 1) * (V_quot - 1) - (32 / 3 : ℝ) * a ^ 3) -
    (Gq.theta - 1) * (V_quot - 1)) (W - W_quot)
  have htri2 := abs_sub (Gq.theta - W_quot + (Gq.theta - 1) * (V_quot - 1) - (32 / 3 : ℝ) * a ^ 3)
    ((Gq.theta - 1) * (V_quot - 1))
  have hm : |(Gq.theta - 1) * (V_quot - 1)| ≤ C * |V_quot - 1| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hth (abs_nonneg _)
  linarith

private lemma sec08_gaussian_ibp_H_mul {R : ℝ} (hR : 0 < R) (B : ℝ → ℝ) (hB : ContDiff ℝ ∞ B)
    (hB_supp : ∀ x : ℝ, R ≤ |x| → B x = 0) :
    (∫ x : ℝ, (sec08H x * B x - 2 * x * deriv B x) *
      DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity x ∂volume) = 0 := by
  let dens := DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity
  let Φ : ℝ → ℝ := fun x => 2 * x * B x * dens x
  have hdens_cd : ContDiff ℝ ∞ dens := by
    have hfun : dens = fun x : ℝ =>
        (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
      funext x; exact DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq x
    rw [hfun]; fun_prop
  have hdens_deriv : ∀ x : ℝ, HasDerivAt dens (-(x / 2) * dens x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -(1 / 4 : ℝ) * y ^ 2) (-(x / 2)) x := by
      have hp := hasDerivAt_pow 2 x
      convert (hp.const_mul (-(1 / 4 : ℝ))) using 1; ring
    have h2 := (h1.exp).const_mul ((4 * Real.pi) ^ (-(1 : ℝ) / 2))
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
      DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq y) |>.congr_deriv ?_
    dsimp only [dens]
    rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq x]; ring
  have hΦ_deriv : ∀ x : ℝ,
      HasDerivAt Φ (-(sec08H x * B x - 2 * x * deriv B x) * dens x) x := by
    intro x
    have hBx : HasDerivAt B (deriv B x) x := (hB.differentiable (by simp) x).hasDerivAt
    have h2x : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hprod := ((h2x.mul hBx).mul (hdens_deriv x))
    refine hprod.congr_deriv ?_
    dsimp only [Pi.mul_apply]
    unfold sec08H
    ring
  have hΦ_cd : ContDiff ℝ 1 Φ := by
    have h2 : ContDiff ℝ 1 (fun x : ℝ => 2 * x) := contDiff_const.mul contDiff_id
    exact ((h2.mul (hB.of_le (by simp))).mul (hdens_cd.of_le (by simp)))
  have hΦ_bd : ∀ x : ℝ, R ≤ |x| → Φ x = 0 := fun x hx => by
    dsimp only [Φ]; rw [hB_supp x hx, mul_zero, zero_mul]
  have h0 := (sec08_integral_deriv_eq_zero_of_compactSupp hΦ_cd hR hΦ_bd).2
  have hderiv_eq : deriv Φ = fun x => -(sec08H x * B x - 2 * x * deriv B x) * dens x :=
    funext fun x => (hΦ_deriv x).deriv
  rw [hderiv_eq] at h0
  have hneg : (∫ x : ℝ, (sec08H x * B x - 2 * x * deriv B x) * dens x ∂volume) =
      -(∫ x : ℝ, -(sec08H x * B x - 2 * x * deriv B x) * dens x ∂volume) := by
    rw [← integral_neg]
    congr 1; funext x; ring
  rw [hneg, h0, neg_zero]

private lemma sec08_abs_exp_sub_one_add_le {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp u - 1 - u| ≤ 2 * u ^ 2 := by
  have hb := Real.exp_bound hu (n := 2) (by norm_num : 0 < 2)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
    Nat.factorial_two, Nat.cast_ofNat] at hb
  have hsub : Real.exp u - 1 - u = Real.exp u - (1 + u) := by ring
  rw [hsub]
  refine le_trans hb ?_
  rw [sq_abs]
  norm_num
  nlinarith [sq_nonneg u]

private lemma sec08_one_sub_exp_mul_one_add_le {u : ℝ} (hu : |u| ≤ 1) :
    |1 - Real.exp (-u) * (1 + u)| ≤ 6 * u ^ 2 := by
  have h1 : 1 - Real.exp (-u) * (1 + u) = Real.exp (-u) * (Real.exp u - 1 - u) := by
    rw [mul_sub, mul_sub, ← Real.exp_add]
    simp; ring
  have hexp_le : Real.exp (-u) ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp hu).2 |> fun _ =>
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp hu).1])
  have hexp1 : Real.exp (1 : ℝ) ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  rw [h1, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-u) * |Real.exp u - 1 - u|
      ≤ 3 * (2 * u ^ 2) := mul_le_mul (le_trans hexp_le hexp1)
        (sec08_abs_exp_sub_one_add_le hu) (abs_nonneg _) (by norm_num)
    _ = 6 * u ^ 2 := by ring

private lemma sec08_cylMeasure_integrable_of_bounded {f : Sec07CylModel → ℝ}
    (hf : Continuous f) {M : ℝ} (hbd : ∀ p : Sec07CylModel, |f p| ≤ M) :
    Integrable f cylMeasure := by
  refine (integrable_const M).mono' hf.aestronglyMeasurable ?_
  filter_upwards with p
  simpa only [Real.norm_eq_abs] using hbd p

private lemma sec08_cylMeasure_axial_cauchySchwarz {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_int : Integrable (fun p : Sec07CylModel => f p.2 ^ 2) cylMeasure)
    (hg_int : Integrable (fun p : Sec07CylModel => g p.2 ^ 2) cylMeasure) :
    Integrable (fun p : Sec07CylModel => |f p.2| * |g p.2|) cylMeasure ∧
      (∫ p : Sec07CylModel, |f p.2| * |g p.2| ∂cylMeasure) ≤
        Real.sqrt (∫ p : Sec07CylModel, f p.2 ^ 2 ∂cylMeasure) *
          Real.sqrt (∫ p : Sec07CylModel, g p.2 ^ 2 ∂cylMeasure) := by
  have hf_lp := (memLp_two_iff_integrable_sq
    (hf_meas.comp continuous_snd.measurable).aestronglyMeasurable |>.mpr hf_int).abs
  have hg_lp := (memLp_two_iff_integrable_sq
    (hg_meas.comp continuous_snd.measurable).aestronglyMeasurable |>.mpr hg_int).abs
  have hlp : Integrable (fun p : Sec07CylModel => |f p.2| * |g p.2|) cylMeasure :=
    MeasureTheory.MemLp.integrable_mul hf_lp hg_lp
  have hf_r : MemLp (fun p : Sec07CylModel => |f p.2|) (ENNReal.ofReal 2) cylMeasure := by
    rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]; exact hf_lp
  have hg_r : MemLp (fun p : Sec07CylModel => |g p.2|) (ENNReal.ofReal 2) cylMeasure := by
    rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]; exact hg_lp
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := 2) (q := 2) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun p : Sec07CylModel => abs_nonneg (f p.2))
    (Filter.Eventually.of_forall fun p : Sec07CylModel => abs_nonneg (g p.2)) hf_r hg_r
  refine ⟨hlp, le_trans hcs ?_⟩
  simp only [Real.rpow_two, sq_abs]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

private lemma sec08_exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hb := Real.exp_bound (by norm_num : |(1 / 2 : ℝ)| ≤ 1) (n := 2) (by norm_num : 0 < 2)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
    Nat.factorial_two, Nat.cast_ofNat] at hb
  norm_num at hb
  linarith [(abs_le.mp hb).2]

private lemma sec08_axial_general_pointwise {L C_F a : ℝ} (hL : 1 ≤ L) (hCF : 0 ≤ C_F)
    (F B q : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B)
    (hF_eq : ∀ x : ℝ, |x| ≤ L → F x = sec08H x)
    (hF_bd : ∀ x : ℝ, |F x| ≤ C_F * (1 + L) ^ 2 ∧ |deriv F x| ≤ C_F * (1 + L))
    (hB_sm : ∀ x : ℝ, |B x| ≤ 1 / 8) (hq_sm : ∀ x : ℝ, |q x| ≤ 1 / 8)
    (haF_bd : ∀ x : ℝ, |a * F x| ≤ 1 / 16 ∧ |a * deriv F x| ≤ 1 / 16) (x : ℝ) :
    |(1 - Real.exp (-q x) * (Real.exp (-(a * F x + B x)) + (a * F x + B x) + q x -
          (1 / 2 : ℝ) * deriv (fun y => a * F y + B y) x ^ 2 + deriv q x ^ 2)) -
        (1 - (Real.exp (-(a * F x)) + a * F x -
          (1 / 2 : ℝ) * deriv (fun y => a * F y) x ^ 2)) +
        a * (sec08H x * B x - 2 * x * deriv B x)| ≤
      8 * q x ^ 2 + 2 * deriv q x ^ 2 +
      4 * |q x| * (a ^ 2 * (F x ^ 2 + deriv F x ^ 2) + |B x| + |deriv B x|) +
      |a| * (C_F + 6) * (1 + L) ^ 2 * (if L ≤ |x| then 1 + x ^ 2 else 0) *
        (|B x| + |deriv B x|) +
      18 * (a ^ 2 * F x ^ 2 * |B x| + B x ^ 2 + deriv B x ^ 2) := by
  let A : ℝ → ℝ := fun y => a * F y + B y
  let j_A : ℝ := 1 - Real.exp (-q x) * (Real.exp (-A x) + A x + q x -
    (1 / 2 : ℝ) * deriv A x ^ 2 + deriv q x ^ 2)
  let j_0 : ℝ := 1 - (Real.exp (-(a * F x)) + a * F x -
    (1 / 2 : ℝ) * deriv (fun y => a * F y) x ^ 2)
  let g_lin_zero : ℝ := a * (sec08H x * B x - 2 * x * deriv B x)
  let tailWeight : ℝ := if L ≤ |x| then 1 + x ^ 2 else 0
  let tailLin_pt : ℝ := |a| * (C_F + 6) * (1 + L) ^ 2 * tailWeight * (|B x| + |deriv B x|)
  change |j_A - j_0 + g_lin_zero| ≤ _
  have hq_le1 : |q x| ≤ 1 := le_trans (hq_sm x) (by norm_num)
  have hB_le1 : |B x| ≤ 1 := le_trans (hB_sm x) (by norm_num)
  have haF_le1 : |a * F x| ≤ 1 := le_trans (haF_bd x).1 (by norm_num)
  have haFd_le1 : |a * deriv F x| ≤ 1 := le_trans (haF_bd x).2 (by norm_num)
  have hexpq_le : Real.exp (-q x) ≤ 2 := by
    have h1 : -q x ≤ 1 / 8 := by linarith [(abs_le.mp (hq_sm x)).1]
    exact (Real.exp_le_exp.mpr h1).trans
      ((Real.exp_le_exp.mpr (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2)).trans sec08_exp_half_le_two)
  have hexpq_sub : |Real.exp (-q x) - 1| ≤ 2 * |q x| := by
    have h1 := sec08_abs_exp_sub_one_le (-q x)
    rw [abs_neg] at h1
    have h2 : Real.exp |q x| ≤ 2 := by
      have hq8 : |q x| ≤ 1 / 2 := le_trans (hq_sm x) (by norm_num)
      exact (Real.exp_le_exp.mpr hq8).trans sec08_exp_half_le_two
    exact le_trans h1 (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  have hderiv_A : deriv A x = a * deriv F x + deriv B x := by
    have hdF : DifferentiableAt ℝ F x := hF.differentiable (by simp) x
    have hdB : DifferentiableAt ℝ B x := hB.differentiable (by simp) x
    have hA_eq : A = (fun y => a * F y) + B := rfl
    rw [hA_eq, deriv_add (hdF.const_mul a) hdB, deriv_const_mul _ hdF]
  have hderiv_aF : deriv (fun y => a * F y) x = a * deriv F x :=
    deriv_const_mul a (hF.differentiable (by simp) x)
  let f_0 : ℝ := Real.exp (-(a * F x)) + a * F x - 1 - (1 / 2 : ℝ) * (a * deriv F x) ^ 2
  let Δ_B : ℝ := Real.exp (-A x) + A x - (Real.exp (-(a * F x)) + a * F x) -
    ((1 / 2 : ℝ) * deriv A x ^ 2 - (1 / 2 : ℝ) * (a * deriv F x) ^ 2)
  have hsplit : j_A - j_0 + g_lin_zero =
      (1 - Real.exp (-q x) * (1 + q x)) - Real.exp (-q x) * deriv q x ^ 2 -
      (Real.exp (-q x) - 1) * f_0 - (Real.exp (-q x) - 1) * Δ_B - (Δ_B - g_lin_zero) := by
    dsimp only [j_A, j_0, f_0, Δ_B]; rw [hderiv_aF]; ring
  have hf0_bd : |f_0| ≤ 2 * (a ^ 2 * F x ^ 2 + a ^ 2 * deriv F x ^ 2) := by
    have h1 : |Real.exp (-(a * F x)) - 1 + a * F x| ≤ 2 * (a * F x) ^ 2 := by
      simpa only [neg_neg, sub_neg_eq_add, neg_sq] using
        sec08_abs_exp_sub_one_add_le (u := -(a * F x)) (by rwa [abs_neg])
    have h2 : |(1 / 2 : ℝ) * (a * deriv F x) ^ 2| ≤ 2 * (a ^ 2 * deriv F x ^ 2) := by
      rw [abs_of_nonneg (by positivity)]; ring_nf; linarith [sq_nonneg (a * deriv F x)]
    calc |f_0| ≤ |Real.exp (-(a * F x)) - 1 + a * F x| + |(1 / 2 : ℝ) * (a * deriv F x) ^ 2| := by
          convert abs_sub (Real.exp (-(a * F x)) - 1 + a * F x)
            ((1 / 2 : ℝ) * (a * deriv F x) ^ 2) using 2; dsimp only [f_0]; ring
      _ ≤ 2 * (a * F x) ^ 2 + 2 * (a ^ 2 * deriv F x ^ 2) := add_le_add h1 h2
      _ = 2 * (a ^ 2 * F x ^ 2 + a ^ 2 * deriv F x ^ 2) := by ring
  have hΔ_eq : Δ_B = a * (F x * B x - deriv F x * deriv B x) +
      ((Real.exp (-(a * F x)) - 1 + a * F x) * (Real.exp (-B x) - 1) -
        a * F x * (Real.exp (-B x) - 1 + B x) + (Real.exp (-B x) - 1 + B x) -
        (1 / 2 : ℝ) * deriv B x ^ 2) := by
    dsimp only [Δ_B, A]
    rw [hderiv_A, show -(a * F x + B x) = -(a * F x) + -B x by ring, Real.exp_add]
    ring
  have hΔ_rem_bd : |(Real.exp (-(a * F x)) - 1 + a * F x) * (Real.exp (-B x) - 1) -
        a * F x * (Real.exp (-B x) - 1 + B x) + (Real.exp (-B x) - 1 + B x) -
        (1 / 2 : ℝ) * deriv B x ^ 2| ≤
      6 * (a ^ 2 * F x ^ 2 * |B x| + B x ^ 2 + deriv B x ^ 2) := by
    have heB1 : |Real.exp (-B x) - 1| ≤ 2 * |B x| := by
      have h1 := sec08_abs_exp_sub_one_le (-B x); rw [abs_neg] at h1
      have h2 : Real.exp |B x| ≤ 2 :=
        (Real.exp_le_exp.mpr (le_trans (hB_sm x) (by norm_num))).trans sec08_exp_half_le_two
      exact le_trans h1 (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    have heB2 : |Real.exp (-B x) - 1 + B x| ≤ 2 * B x ^ 2 := by
      simpa only [neg_neg, sub_neg_eq_add, neg_sq] using
        sec08_abs_exp_sub_one_add_le (u := -B x) (by rwa [abs_neg])
    have heaF2 : |Real.exp (-(a * F x)) - 1 + a * F x| ≤ 2 * (a * F x) ^ 2 := by
      simpa only [neg_neg, sub_neg_eq_add, neg_sq] using
        sec08_abs_exp_sub_one_add_le (u := -(a * F x)) (by rwa [abs_neg])
    have t1 : |(Real.exp (-(a * F x)) - 1 + a * F x) * (Real.exp (-B x) - 1)| ≤
        4 * a ^ 2 * F x ^ 2 * |B x| := by
      rw [abs_mul]
      calc _ ≤ (2 * (a * F x) ^ 2) * (2 * |B x|) :=
            mul_le_mul heaF2 heB1 (abs_nonneg _) (by positivity)
        _ = 4 * a ^ 2 * F x ^ 2 * |B x| := by ring
    have t2 : |a * F x * (Real.exp (-B x) - 1 + B x)| ≤ 2 * B x ^ 2 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul haF_le1 heB2 (abs_nonneg _) zero_le_one) (by linarith)
    have t4 : |(1 / 2 : ℝ) * deriv B x ^ 2| ≤ deriv B x ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; linarith [sq_nonneg (deriv B x)]
    have tri := abs_sub ((Real.exp (-(a * F x)) - 1 + a * F x) * (Real.exp (-B x) - 1) -
      a * F x * (Real.exp (-B x) - 1 + B x) + (Real.exp (-B x) - 1 + B x))
      ((1 / 2 : ℝ) * deriv B x ^ 2)
    have tri2 := abs_add_le ((Real.exp (-(a * F x)) - 1 + a * F x) * (Real.exp (-B x) - 1) -
      a * F x * (Real.exp (-B x) - 1 + B x)) (Real.exp (-B x) - 1 + B x)
    have tri3 := abs_sub ((Real.exp (-(a * F x)) - 1 + a * F x) * (Real.exp (-B x) - 1))
      (a * F x * (Real.exp (-B x) - 1 + B x))
    linarith [sq_nonneg (a * F x), sq_nonneg (B x), sq_nonneg (deriv B x),
      (by positivity : 0 ≤ a ^ 2 * F x ^ 2 * |B x|)]
  have hΔ_bd : |Δ_B| ≤ |B x| + |deriv B x| +
      6 * (a ^ 2 * F x ^ 2 * |B x| + B x ^ 2 + deriv B x ^ 2) := by
    have hlin : |a * (F x * B x - deriv F x * deriv B x)| ≤ |B x| + |deriv B x| := by
      have hm1 : |a * F x * B x| ≤ 1 * |B x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right haF_le1 (abs_nonneg _)
      have hm2 : |a * deriv F x * deriv B x| ≤ 1 * |deriv B x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right haFd_le1 (abs_nonneg _)
      calc |a * (F x * B x - deriv F x * deriv B x)|
          = |a * F x * B x - a * deriv F x * deriv B x| := by congr 1; ring
        _ ≤ |a * F x * B x| + |a * deriv F x * deriv B x| := abs_sub _ _
        _ ≤ 1 * |B x| + 1 * |deriv B x| := add_le_add hm1 hm2
        _ = |B x| + |deriv B x| := by ring
    rw [hΔ_eq]
    exact le_trans (abs_add_le _ _) (add_le_add hlin hΔ_rem_bd)
  have hlin_tail_bd :
      |a * (F x * B x - deriv F x * deriv B x) - g_lin_zero| ≤ tailLin_pt := by
    dsimp only [g_lin_zero, tailLin_pt, tailWeight]
    have hdiff : a * (F x * B x - deriv F x * deriv B x) -
        a * (sec08H x * B x - 2 * x * deriv B x) =
        a * ((F x - sec08H x) * B x - (deriv F x - 2 * x) * deriv B x) := by ring
    rw [hdiff, abs_mul]
    by_cases hxL : |x| < L
    · have ho : IsOpen {y : ℝ | |y| < L} := isOpen_lt continuous_abs continuous_const
      have hev : F =ᶠ[𝓝 x] sec08H := by
        filter_upwards [ho.mem_nhds hxL] with y hy
        exact hF_eq y hy.le
      have hder : deriv F x = 2 * x := by
        rw [hev.deriv_eq]
        have hs : HasDerivAt sec08H (2 * x) x := by
          unfold sec08H
          convert ((hasDerivAt_pow 2 x).sub_const 2) using 1
          norm_num
        exact hs.deriv
      rw [hF_eq x hxL.le, hder, sub_self, sub_self, zero_mul, zero_mul, sub_zero, abs_zero,
        mul_zero]
      split_ifs <;> positivity
    · have hge : L ≤ |x| := not_lt.mp hxL
      have hite : (if L ≤ |x| then 1 + x ^ 2 else 0) = 1 + x ^ 2 := by simp [hge]
      rw [hite]
      have h1L : 1 ≤ (1 + L) ^ 2 :=
        calc (1 : ℝ) = 1 ^ 2 := by norm_num
          _ ≤ (1 + L) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      have h1x : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
      have hF_diff : |F x - sec08H x| ≤ (C_F + 6) * (1 + L) ^ 2 * (1 + x ^ 2) := by
        have hs_bd : |sec08H x| ≤ 2 * (1 + x ^ 2) := by
          unfold sec08H
          exact (abs_sub _ _).trans (by rw [abs_pow, sq_abs]; norm_num; linarith [sq_nonneg x])
        have hsum : C_F * (1 + L) ^ 2 * (1 + x ^ 2) + (1 + L) ^ 2 * (2 * (1 + x ^ 2)) ≤
            (C_F + 6) * (1 + L) ^ 2 * (1 + x ^ 2) := by
          have hex : (C_F + 6) * (1 + L) ^ 2 * (1 + x ^ 2) -
              (C_F * (1 + L) ^ 2 * (1 + x ^ 2) + (1 + L) ^ 2 * (2 * (1 + x ^ 2))) =
              4 * (1 + L) ^ 2 * (1 + x ^ 2) := by ring
          linarith [mul_nonneg (by positivity : 0 ≤ 4 * (1 + L) ^ 2)
            (by positivity : 0 ≤ 1 + x ^ 2)]
        calc |F x - sec08H x| ≤ |F x| + |sec08H x| := abs_sub _ _
          _ ≤ C_F * (1 + L) ^ 2 * 1 + 1 * (2 * (1 + x ^ 2)) := by
              linarith [(hF_bd x).1]
          _ ≤ C_F * (1 + L) ^ 2 * (1 + x ^ 2) + (1 + L) ^ 2 * (2 * (1 + x ^ 2)) :=
              add_le_add (mul_le_mul_of_nonneg_left h1x (by positivity))
                (mul_le_mul_of_nonneg_right h1L (by positivity))
          _ ≤ (C_F + 6) * (1 + L) ^ 2 * (1 + x ^ 2) := hsum
      have hd_diff : |deriv F x - 2 * x| ≤ (C_F + 6) * (1 + L) ^ 2 * (1 + x ^ 2) := by
        have h2x : |2 * x| ≤ 2 * (1 + x ^ 2) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [sq_nonneg (|x| - 1), sq_abs x]
        have hCF_L : C_F * (1 + L) ≤ C_F * (1 + L) ^ 2 := by
          have h1L' : 1 + L ≤ (1 + L) ^ 2 := by
            rw [sq]; exact le_mul_of_one_le_right (by linarith) (by linarith)
          exact mul_le_mul_of_nonneg_left h1L' hCF
        have hsum : C_F * (1 + L) ^ 2 * (1 + x ^ 2) + (1 + L) ^ 2 * (2 * (1 + x ^ 2)) ≤
            (C_F + 6) * (1 + L) ^ 2 * (1 + x ^ 2) := by
          have hex : (C_F + 6) * (1 + L) ^ 2 * (1 + x ^ 2) -
              (C_F * (1 + L) ^ 2 * (1 + x ^ 2) + (1 + L) ^ 2 * (2 * (1 + x ^ 2))) =
              4 * (1 + L) ^ 2 * (1 + x ^ 2) := by ring
          linarith [mul_nonneg (by positivity : 0 ≤ 4 * (1 + L) ^ 2)
            (by positivity : 0 ≤ 1 + x ^ 2)]
        calc |deriv F x - 2 * x| ≤ |deriv F x| + |2 * x| := abs_sub _ _
          _ ≤ C_F * (1 + L) ^ 2 * 1 + 1 * (2 * (1 + x ^ 2)) := by
              linarith [(hF_bd x).2]
          _ ≤ C_F * (1 + L) ^ 2 * (1 + x ^ 2) + (1 + L) ^ 2 * (2 * (1 + x ^ 2)) :=
              add_le_add (mul_le_mul_of_nonneg_left h1x (by positivity))
                (mul_le_mul_of_nonneg_right h1L (by positivity))
          _ ≤ (C_F + 6) * (1 + L) ^ 2 * (1 + x ^ 2) := hsum
      have hin : |(F x - sec08H x) * B x - (deriv F x - 2 * x) * deriv B x| ≤
          (C_F + 6) * (1 + L) ^ 2 * (1 + x ^ 2) * (|B x| + |deriv B x|) := by
        calc |(F x - sec08H x) * B x - (deriv F x - 2 * x) * deriv B x|
            ≤ |(F x - sec08H x) * B x| + |(deriv F x - 2 * x) * deriv B x| := abs_sub _ _
          _ = |F x - sec08H x| * |B x| + |deriv F x - 2 * x| * |deriv B x| := by
              rw [abs_mul, abs_mul]
          _ ≤ ((C_F + 6) * (1 + L) ^ 2 * (1 + x ^ 2)) * |B x| +
                ((C_F + 6) * (1 + L) ^ 2 * (1 + x ^ 2)) * |deriv B x| :=
              add_le_add (mul_le_mul_of_nonneg_right hF_diff (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hd_diff (abs_nonneg _))
          _ = _ := by ring
      calc |a| * |(F x - sec08H x) * B x - (deriv F x - 2 * x) * deriv B x|
          ≤ |a| * ((C_F + 6) * (1 + L) ^ 2 * (1 + x ^ 2) * (|B x| + |deriv B x|)) :=
            mul_le_mul_of_nonneg_left hin (abs_nonneg _)
        _ = |a| * (C_F + 6) * (1 + L) ^ 2 * (1 + x ^ 2) * (|B x| + |deriv B x|) := by ring
  have hq1_bd : |1 - Real.exp (-q x) * (1 + q x)| ≤ 6 * q x ^ 2 :=
    sec08_one_sub_exp_mul_one_add_le hq_le1
  have htri_all := abs_sub ((1 - Real.exp (-q x) * (1 + q x)) - Real.exp (-q x) * deriv q x ^ 2 -
      (Real.exp (-q x) - 1) * f_0 - (Real.exp (-q x) - 1) * Δ_B) (Δ_B - g_lin_zero)
  have htri_1 := abs_sub ((1 - Real.exp (-q x) * (1 + q x)) - Real.exp (-q x) * deriv q x ^ 2 -
      (Real.exp (-q x) - 1) * f_0) ((Real.exp (-q x) - 1) * Δ_B)
  have htri_2 := abs_sub ((1 - Real.exp (-q x) * (1 + q x)) - Real.exp (-q x) * deriv q x ^ 2)
      ((Real.exp (-q x) - 1) * f_0)
  have htri_3 := abs_sub (1 - Real.exp (-q x) * (1 + q x)) (Real.exp (-q x) * deriv q x ^ 2)
  have hq_exp_der : |Real.exp (-q x) * deriv q x ^ 2| ≤ 2 * deriv q x ^ 2 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right hexpq_le (sq_nonneg _)
  have hq_f0 : |(Real.exp (-q x) - 1) * f_0| ≤
      4 * |q x| * (a ^ 2 * (F x ^ 2 + deriv F x ^ 2)) := by
    rw [abs_mul]
    calc |Real.exp (-q x) - 1| * |f_0|
        ≤ (2 * |q x|) * (2 * (a ^ 2 * F x ^ 2 + a ^ 2 * deriv F x ^ 2)) :=
          mul_le_mul hexpq_sub hf0_bd (abs_nonneg _) (by positivity)
      _ = 4 * |q x| * (a ^ 2 * (F x ^ 2 + deriv F x ^ 2)) := by ring
  have hq_Δ : |(Real.exp (-q x) - 1) * Δ_B| ≤
      2 * |q x| * (|B x| + |deriv B x|) +
        12 * (a ^ 2 * F x ^ 2 * |B x| + B x ^ 2 + deriv B x ^ 2) := by
    rw [abs_mul]
    let T_B : ℝ := a ^ 2 * F x ^ 2 * |B x| + B x ^ 2 + deriv B x ^ 2
    have hTB_nn : 0 ≤ T_B := by dsimp only [T_B]; positivity
    have h1 : 2 * |q x| * (6 * T_B) ≤ 12 * T_B := by
      calc 2 * |q x| * (6 * T_B) = (12 * |q x|) * T_B := by ring
        _ ≤ 12 * 1 * T_B := mul_le_mul_of_nonneg_right (by linarith) hTB_nn
        _ = 12 * T_B := by ring
    calc |Real.exp (-q x) - 1| * |Δ_B|
        ≤ (2 * |q x|) * (|B x| + |deriv B x| + 6 * T_B) :=
          mul_le_mul hexpq_sub hΔ_bd (abs_nonneg _) (by positivity)
      _ ≤ _ := by linarith
  have hΔ_glin : |Δ_B - g_lin_zero| ≤ tailLin_pt +
      6 * (a ^ 2 * F x ^ 2 * |B x| + B x ^ 2 + deriv B x ^ 2) := by
    have heq : Δ_B - g_lin_zero =
        (a * (F x * B x - deriv F x * deriv B x) - g_lin_zero) +
        ((Real.exp (-(a * F x)) - 1 + a * F x) * (Real.exp (-B x) - 1) -
          a * F x * (Real.exp (-B x) - 1 + B x) + (Real.exp (-B x) - 1 + B x) -
          (1 / 2 : ℝ) * deriv B x ^ 2) := by
      rw [hΔ_eq]; ring
    rw [heq]
    exact le_trans (abs_add_le _ _) (add_le_add hlin_tail_bd hΔ_rem_bd)
  rw [hsplit]
  dsimp only [tailLin_pt, tailWeight] at hΔ_glin
  linarith [sq_nonneg (q x), abs_nonneg (q x), abs_nonneg (B x), abs_nonneg (deriv B x),
    sq_nonneg (B x), sq_nonneg (deriv B x), sq_nonneg (a * F x), sq_nonneg (deriv F x),
    (by positivity : 0 ≤ a ^ 2 * F x ^ 2 * |B x|),
    (by positivity : 0 ≤ |q x| * (|B x| + |deriv B x|))]

private lemma sec08_two_abs_mul_le (u v : ℝ) : 2 * |u| * |v| ≤ u ^ 2 + v ^ 2 := by
  rw [← sq_abs u, ← sq_abs v]
  nlinarith [sq_nonneg (|u| - |v|)]

private lemma sec08_hrhs_combine {CF Kt L4 a2 Nax eL I1 I2 I3 : ℝ}
    (hCF : 0 ≤ CF) (hKt : 0 ≤ Kt) (hL4 : 1 ≤ L4) (ha2 : 0 ≤ a2) (hNax : 0 ≤ Nax)
    (heL : 0 ≤ eL)
    (h1 : I1 ≤ 18 * CF ^ 2 * L4 * (a2 * Nax))
    (h2 : I2 ≤ 20 * (2 * Nax ^ 2))
    (h3 : I3 ≤ Kt * (CF + 6) ^ 2 * L4 * eL + Nax ^ 2) :
    I1 + I2 + I3 ≤ (400 * (CF + 1) ^ 2 + Kt * (CF + 6) ^ 2 + 400) * L4 *
      (a2 * Nax + Nax ^ 2 + eL) := by
  have hc : 18 * CF ^ 2 ≤ 400 * (CF + 1) ^ 2 := by
    linarith [hCF, sq_nonneg CF]
  have h18C : 18 * CF ^ 2 * L4 * (a2 * Nax) ≤ 400 * (CF + 1) ^ 2 * L4 * (a2 * Nax) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (mul_nonneg ha2 hNax)
  have h20 : 20 * (2 * Nax ^ 2) + Nax ^ 2 ≤ 400 * L4 * Nax ^ 2 := by
    have hm : 41 * Nax ^ 2 ≤ 400 * L4 * Nax ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hL4]) (sq_nonneg _)
    linarith [hm]
  have ha : 0 ≤ (Kt * (CF + 6) ^ 2 + 400) * L4 * (a2 * Nax) := by
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (mul_nonneg ha2 hNax)
  have hb : 0 ≤ (400 * (CF + 1) ^ 2 + Kt * (CF + 6) ^ 2) * L4 * Nax ^ 2 := by
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (sq_nonneg _)
  have hd : 0 ≤ (400 * (CF + 1) ^ 2 + 400) * L4 * eL := by
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) heL
  have hexp : (400 * (CF + 1) ^ 2 + Kt * (CF + 6) ^ 2 + 400) * L4 * (a2 * Nax + Nax ^ 2 + eL) =
      400 * (CF + 1) ^ 2 * L4 * (a2 * Nax) + (Kt * (CF + 6) ^ 2 + 400) * L4 * (a2 * Nax) +
      400 * L4 * Nax ^ 2 + (400 * (CF + 1) ^ 2 + Kt * (CF + 6) ^ 2) * L4 * Nax ^ 2 +
      Kt * (CF + 6) ^ 2 * L4 * eL + (400 * (CF + 1) ^ 2 + 400) * L4 * eL := by ring
  linarith [h1, h2, h3, h18C, h20, ha, hb, hd]

private lemma sec08_kTail_integrable :
    Integrable (fun y : ℝ => (1 + y ^ 2) ^ 2 * Real.exp (-(1 / 16 : ℝ) * y ^ 2)) volume := by
  have hpg : PolynomialGrowth (fun z : ℝ => (1 + z ^ 2) ^ 2) :=
    ((PolynomialGrowth.const 1).add (PolynomialGrowth.id.pow 2)).pow 2
  have h_rf := PolynomialGrowth.integrable_mul_rfGaussianDensity hpg
  have h_scaled : Integrable
      (fun z : ℝ => (1 + (2 * z) ^ 2) ^ 2 * Real.exp (-(1 / 16 : ℝ) * (2 * z) ^ 2)) volume := by
    refine (h_rf.const_mul (16 * (4 * Real.pi) ^ (1 / 2 : ℝ))).mono' ?_ ?_
    · fun_prop
    · filter_upwards with z
      have hnn : 0 ≤ (1 + (2 * z) ^ 2) ^ 2 * Real.exp (-(1 / 16 : ℝ) * (2 * z) ^ 2) := by
        positivity
      rw [Real.norm_of_nonneg hnn]
      have hsq : (1 + (2 * z) ^ 2) ^ 2 ≤ 16 * (1 + z ^ 2) ^ 2 := by nlinarith [sq_nonneg z]
      have hexp : Real.exp (-(1 / 16 : ℝ) * (2 * z) ^ 2) =
          (4 * Real.pi) ^ (1 / 2 : ℝ) *
            DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity z := by
        rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq, ← mul_assoc,
          ← Real.rpow_add (by positivity : 0 < 4 * Real.pi)]
        have hpow : (4 * Real.pi) ^ ((1 / 2 : ℝ) + -(1 : ℝ) / 2) = 1 := by norm_num
        rw [hpow, one_mul, show -(1 / 16 : ℝ) * (2 * z) ^ 2 = -(1 / 4 : ℝ) * z ^ 2 by ring]
      rw [hexp]
      calc (1 + (2 * z) ^ 2) ^ 2 * ((4 * Real.pi) ^ (1 / 2 : ℝ) *
              DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity z)
          ≤ (16 * (1 + z ^ 2) ^ 2) * ((4 * Real.pi) ^ (1 / 2 : ℝ) *
              DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity z) :=
            mul_le_mul_of_nonneg_right hsq
              (mul_nonneg (by positivity)
                (DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_nonneg z))
        _ = _ := by ring
  have hres := h_scaled.comp_mul_left' (by norm_num : (1 / 2 : ℝ) ≠ 0)
  exact hres.congr (Filter.Eventually.of_forall fun y => by ring_nf)

private lemma sec08_axial_general_diff_bd (Gq : CylDeckGroup.{u}) {L R C_F : ℝ}
    (hL : 1 ≤ L) (hLR : L + 1 ≤ R) (hCF : 0 ≤ C_F) (F B q : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B) (hq : ContDiff ℝ ∞ q)
    (hF_eq : ∀ x : ℝ, |x| ≤ L → F x = sec08H x)
    (hF_supp : ∀ x : ℝ, L + 1 ≤ |x| → F x = 0)
    (hF_bd : ∀ x : ℝ, |F x| ≤ C_F * (1 + L) ^ 2 ∧ |deriv F x| ≤ C_F * (1 + L))
    (hB_supp : ∀ x : ℝ, R ≤ |x| → B x = 0)
    (hq_supp : ∀ x : ℝ, R ≤ |x| → q x = 0)
    (hB_sm : ∀ x : ℝ, |B x| ≤ 1 / 8)
    (hq_sm : ∀ x : ℝ, |q x| ≤ 1 / 8)
    {a : ℝ} (ha : |a| ≤ 1 / (16 * max C_F 1 * (1 + L) ^ 2)) :
    let A : ℝ → ℝ := fun x => a * F x + B x
    let hA : ContDiff ℝ ∞ A := (hF.const_smul a).add hB
    let N_ax : ℝ :=
      Real.sqrt (∫ p : Sec07CylModel, B p.2 ^ 2 + deriv B p.2 ^ 2 ∂cylMeasure) +
        Real.sqrt (∫ p : Sec07CylModel, q p.2 ^ 2 + deriv q p.2 ^ 2 ∂cylMeasure)
    let K_tail : ℝ := ∫ y : ℝ, (1 + y ^ 2) ^ 2 * Real.exp (-(1 / 16 : ℝ) * y ^ 2)
    let K_mid : ℝ :=
      400 * (C_F + 1) ^ 2 + (4 * Real.pi) ^ (-(1 : ℝ) / 2) * K_tail * (C_F + 6) ^ 2 + 400
    |(Gq.theta - modelWQuot Gq (axialMet A hA) (axialPot Gq.c A q) +
          (Gq.theta - 1) * (modelMassQuot Gq (axialMet A hA) (axialPot Gq.c A q) - 1)) -
        (Gq.theta - modelWQuot Gq (axialMet (fun x => a * F x) (hF.const_smul a))
          (axialPot Gq.c (fun x => a * F x) (fun _ => 0)))| ≤
      K_mid * (1 + L) ^ 4 *
        (a ^ 2 * N_ax + N_ax ^ 2 + |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) := by
  intro A hA N_ax K_tail K_mid
  let dens := DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity
  have hK_tail_int :
      Integrable (fun y : ℝ => (1 + y ^ 2) ^ 2 * Real.exp (-(1 / 16 : ℝ) * y ^ 2)) volume :=
    sec08_kTail_integrable
  have hK_tail_nn : 0 ≤ K_tail := integral_nonneg fun _ => by positivity
  have hR_pos : 0 < R := by linarith
  have hA_supp : ∀ x : ℝ, R ≤ |x| → A x = 0 := fun x hx => by
    dsimp only [A]
    rw [hF_supp x (le_trans hLR hx), hB_supp x hx, mul_zero, zero_add]
  have haF_supp : ∀ x : ℝ, R ≤ |x| → a * F x = 0 := fun x hx => by
    rw [hF_supp x (le_trans hLR hx), mul_zero]
  have hM_A := modelMassQuot_axialMet Gq A q hA hq hR_pos hq_supp
  have hW_A := modelWQuot_axialMet_eq Gq A q hA hq hR_pos hA_supp hq_supp
  have hM_0 := modelMassQuot_axialMet Gq (fun x => a * F x) (fun _ => 0)
    (hF.const_smul a) contDiff_const hR_pos (fun _ _ => rfl)
  have hW_0 := modelWQuot_axialMet_eq Gq (fun x => a * F x) (fun _ => 0)
    (hF.const_smul a) contDiff_const hR_pos haF_supp (fun _ _ => rfl)
  have hM_0_one : modelMassQuot Gq (axialMet (fun x => a * F x) (hF.const_smul a))
      (axialPot Gq.c (fun x => a * F x) (fun _ => 0)) = 1 := by
    rw [hM_0]; simpa only [neg_zero, Real.exp_zero] using integral_cylMeasure_one
  let j_A : ℝ → ℝ := fun x =>
    1 - Real.exp (-q x) * (Real.exp (-A x) + A x + q x - (1 / 2 : ℝ) * deriv A x ^ 2 +
      deriv q x ^ 2)
  let j_0 : ℝ → ℝ := fun x =>
    1 - (Real.exp (-(a * F x)) + a * F x - (1 / 2 : ℝ) * deriv (fun y => a * F y) x ^ 2)
  have hderiv_supp : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → (∀ x : ℝ, R ≤ |x| → g x = 0) →
      ∀ x : ℝ, R + 1 ≤ |x| → deriv g x = 0 := by
    intro g hg hgs x hx
    have hgt : R < |x| := by linarith
    have hev : g =ᶠ[𝓝 x] 0 := by
      have ho : IsOpen {y : ℝ | R < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [ho.mem_nhds hgt] with y hy
      exact hgs y hy.le
    rw [hev.deriv_eq]
    exact deriv_const x 0
  have hj_A_int : Integrable (fun p : Sec07CylModel => j_A p.2) cylMeasure := by
    have hj_1d : Continuous j_A := by
      have hAc := hA.continuous; have hAdc := hA.continuous_deriv (by simp)
      have hqc := hq.continuous; have hqdc := hq.continuous_deriv (by simp)
      dsimp only [j_A]; fun_prop
    have hj_supp : ∀ x : ℝ, R + 1 ≤ |x| → j_A x = 0 := fun x hx => by
      have hxR : R ≤ |x| := by linarith
      dsimp only [j_A]
      rw [hA_supp x hxR, hq_supp x hxR, hderiv_supp hA hA_supp x hx, hderiv_supp hq hq_supp x hx]
      norm_num
    obtain ⟨M0, _, hM0⟩ :=
      sec08_bounded_of_compactSupp hj_1d (by linarith : 0 < R + 1) hj_supp
    exact sec08_cylMeasure_integrable_of_bounded (hj_1d.comp continuous_snd) fun p => hM0 p.2
  have hj_0_int : Integrable (fun p : Sec07CylModel => j_0 p.2) cylMeasure := by
    have hj_1d : Continuous j_0 := by
      have haFc := (hF.const_smul a).continuous
      have haFdc := (hF.const_smul a).continuous_deriv (by simp)
      dsimp only [j_0]; fun_prop
    have hj_supp : ∀ x : ℝ, R + 1 ≤ |x| → j_0 x = 0 := fun x hx => by
      have hxR : R ≤ |x| := by linarith
      have haFd0 : deriv (fun y => a * F y) x = 0 := by
        have heq : (fun y => a * F y) = a • F := rfl
        rw [heq, deriv_const_smul _ ((hF.differentiable (by simp)) x)]
        have hF0 : deriv F x = 0 :=
          hderiv_supp hF (fun y hy => hF_supp y (le_trans hLR hy)) x hx
        rw [hF0, smul_zero]
      dsimp only [j_0]
      rw [haF_supp x hxR, haFd0]
      norm_num
    obtain ⟨M0, _, hM0⟩ :=
      sec08_bounded_of_compactSupp hj_1d (by linarith : 0 < R + 1) hj_supp
    exact sec08_cylMeasure_integrable_of_bounded (hj_1d.comp continuous_snd) fun p => hM0 p.2
  have hJ_A_eq : Gq.theta - modelWQuot Gq (axialMet A hA) (axialPot Gq.c A q) +
      (Gq.theta - 1) * (modelMassQuot Gq (axialMet A hA) (axialPot Gq.c A q) - 1) =
      ∫ p : Sec07CylModel, j_A p.2 ∂cylMeasure := by
    have h1 : Gq.theta - modelWQuot Gq (axialMet A hA) (axialPot Gq.c A q) +
        (Gq.theta - 1) * (modelMassQuot Gq (axialMet A hA) (axialPot Gq.c A q) - 1) =
        1 - (modelWQuot Gq (axialMet A hA) (axialPot Gq.c A q) -
          (Gq.c - 2) * modelMassQuot Gq (axialMet A hA) (axialPot Gq.c A q)) := by
      unfold CylDeckGroup.theta; ring
    have hsub_eq : (fun p : Sec07CylModel =>
          Real.exp (-q p.2) * (Real.exp (-A p.2) + A p.2 + q p.2 -
            (1 / 2 : ℝ) * deriv A p.2 ^ 2 + deriv q p.2 ^ 2)) =
        fun p : Sec07CylModel => (1 : ℝ) - j_A p.2 := by
      funext p; dsimp only [j_A]; ring
    rw [h1, hW_A, hsub_eq]
    have h2 := integral_sub (integrable_const (1 : ℝ))
      ((integrable_const (1 : ℝ)).sub hj_A_int)
    simp only [Pi.sub_apply] at h2
    rw [integral_cylMeasure_one] at h2
    have hjj : (fun p : Sec07CylModel => (1 : ℝ) - ((1 : ℝ) - j_A p.2)) =
        fun p : Sec07CylModel => j_A p.2 := by funext p; ring
    rw [hjj] at h2
    exact h2.symm
  have hJ_0_eq : Gq.theta -
      modelWQuot Gq (axialMet (fun x => a * F x) (hF.const_smul a))
        (axialPot Gq.c (fun x => a * F x) (fun _ => 0)) =
      ∫ p : Sec07CylModel, j_0 p.2 ∂cylMeasure := by
    have h1 : Gq.theta -
        modelWQuot Gq (axialMet (fun x => a * F x) (hF.const_smul a))
          (axialPot Gq.c (fun x => a * F x) (fun _ => 0)) =
        1 - (modelWQuot Gq (axialMet (fun x => a * F x) (hF.const_smul a))
            (axialPot Gq.c (fun x => a * F x) (fun _ => 0)) -
          (Gq.c - 2) * modelMassQuot Gq (axialMet (fun x => a * F x) (hF.const_smul a))
            (axialPot Gq.c (fun x => a * F x) (fun _ => 0))) := by
      rw [hM_0_one]; unfold CylDeckGroup.theta; ring
    have h0sub : (fun p : Sec07CylModel =>
          Real.exp (-(0 : ℝ)) * (Real.exp (-(a * F p.2)) + a * F p.2 + (0 : ℝ) -
            (1 / 2 : ℝ) * deriv (fun y => a * F y) p.2 ^ 2 +
            deriv (fun _ : ℝ => (0 : ℝ)) p.2 ^ 2)) =
        fun p => (1 : ℝ) - j_0 p.2 := by
      funext p
      dsimp only [j_0]
      simp only [neg_zero, Real.exp_zero, one_mul, add_zero, deriv_const', ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      ring
    rw [h1, hW_0, h0sub]
    have h2 := integral_sub (integrable_const (1 : ℝ))
      ((integrable_const (1 : ℝ)).sub hj_0_int)
    simp only [Pi.sub_apply] at h2
    rw [integral_cylMeasure_one] at h2
    have hjj : (fun p : Sec07CylModel => (1 : ℝ) - ((1 : ℝ) - j_0 p.2)) =
        fun p : Sec07CylModel => j_0 p.2 := by funext p; ring
    rw [hjj] at h2
    exact h2.symm
  have hdiff_eq : (Gq.theta - modelWQuot Gq (axialMet A hA) (axialPot Gq.c A q) +
        (Gq.theta - 1) * (modelMassQuot Gq (axialMet A hA) (axialPot Gq.c A q) - 1)) -
      (Gq.theta - modelWQuot Gq (axialMet (fun x => a * F x) (hF.const_smul a))
        (axialPot Gq.c (fun x => a * F x) (fun _ => 0))) =
      ∫ p : Sec07CylModel, (j_A p.2 - j_0 p.2) ∂cylMeasure := by
    rw [hJ_A_eq, hJ_0_eq, ← integral_sub hj_A_int hj_0_int]
  have hB_sq_int : Integrable (fun p : Sec07CylModel => B p.2 ^ 2) cylMeasure := by
    obtain ⟨MB, _, hMB⟩ := sec08_bounded_of_compactSupp hB.continuous hR_pos hB_supp
    exact sec08_cylMeasure_integrable_of_bounded (hB.continuous.comp continuous_snd |>.pow 2)
      fun p => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMB p.2) 2
  have hBd_sq_int : Integrable (fun p : Sec07CylModel => deriv B p.2 ^ 2) cylMeasure := by
    have hBc := hB.continuous_deriv (by simp)
    obtain ⟨MBd, _, hMBd⟩ := sec08_bounded_of_compactSupp hBc (by linarith : 0 < R + 1)
      (hderiv_supp hB hB_supp)
    exact sec08_cylMeasure_integrable_of_bounded (hBc.comp continuous_snd |>.pow 2)
      fun p => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMBd p.2) 2
  have hq_sq_int : Integrable (fun p : Sec07CylModel => q p.2 ^ 2) cylMeasure := by
    obtain ⟨Mq, _, hMq⟩ := sec08_bounded_of_compactSupp hq.continuous hR_pos hq_supp
    exact sec08_cylMeasure_integrable_of_bounded (hq.continuous.comp continuous_snd |>.pow 2)
      fun p => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMq p.2) 2
  have hqd_sq_int : Integrable (fun p : Sec07CylModel => deriv q p.2 ^ 2) cylMeasure := by
    have hqc := hq.continuous_deriv (by simp)
    obtain ⟨Mqd, _, hMqd⟩ := sec08_bounded_of_compactSupp hqc (by linarith : 0 < R + 1)
      (hderiv_supp hq hq_supp)
    exact sec08_cylMeasure_integrable_of_bounded (hqc.comp continuous_snd |>.pow 2)
      fun p => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMqd p.2) 2
  let NB : ℝ := Real.sqrt (∫ p : Sec07CylModel, B p.2 ^ 2 + deriv B p.2 ^ 2 ∂cylMeasure)
  let Nq : ℝ := Real.sqrt (∫ p : Sec07CylModel, q p.2 ^ 2 + deriv q p.2 ^ 2 ∂cylMeasure)
  have hNB_nn : 0 ≤ NB := Real.sqrt_nonneg _
  have hNq_nn : 0 ≤ Nq := Real.sqrt_nonneg _
  have hN_eq : N_ax = NB + Nq := rfl
  have hB2_le : (∫ p : Sec07CylModel, B p.2 ^ 2 ∂cylMeasure) ≤ NB ^ 2 := by
    rw [Real.sq_sqrt (integral_nonneg fun p => by positivity)]
    exact integral_mono hB_sq_int (hB_sq_int.add hBd_sq_int)
      fun p => by linarith [sq_nonneg (deriv B p.2)]
  have hBd2_le : (∫ p : Sec07CylModel, deriv B p.2 ^ 2 ∂cylMeasure) ≤ NB ^ 2 := by
    rw [Real.sq_sqrt (integral_nonneg fun p => by positivity)]
    exact integral_mono hBd_sq_int (hB_sq_int.add hBd_sq_int)
      fun p => by linarith [sq_nonneg (B p.2)]
  have hq2_le : (∫ p : Sec07CylModel, q p.2 ^ 2 ∂cylMeasure) ≤ Nq ^ 2 := by
    rw [Real.sq_sqrt (integral_nonneg fun p => by positivity)]
    exact integral_mono hq_sq_int (hq_sq_int.add hqd_sq_int)
      fun p => by linarith [sq_nonneg (deriv q p.2)]
  have hqd2_le : (∫ p : Sec07CylModel, deriv q p.2 ^ 2 ∂cylMeasure) ≤ Nq ^ 2 := by
    rw [Real.sq_sqrt (integral_nonneg fun p => by positivity)]
    exact integral_mono hqd_sq_int (hq_sq_int.add hqd_sq_int)
      fun p => by linarith [sq_nonneg (q p.2)]
  have h1sq : Integrable (fun p : Sec07CylModel => (1 : ℝ) ^ 2) cylMeasure :=
    (integrable_const (1 : ℝ)).congr (Filter.Eventually.of_forall fun _ : Sec07CylModel => by
      norm_num)
  have hB_L1 : (∫ p : Sec07CylModel, |B p.2| ∂cylMeasure) ≤ NB := by
    have hcs := sec08_cylMeasure_axial_cauchySchwarz hB.continuous.measurable measurable_const
      hB_sq_int h1sq
    have hr := hcs.2
    simp only [abs_one, mul_one, one_pow, integral_cylMeasure_one, Real.sqrt_one] at hr
    exact le_trans hr (Real.sqrt_le_sqrt hB2_le |>.trans (by rw [Real.sqrt_sq hNB_nn]))
  have hq_L1 : (∫ p : Sec07CylModel, |q p.2| ∂cylMeasure) ≤ Nq := by
    have hcs := sec08_cylMeasure_axial_cauchySchwarz hq.continuous.measurable measurable_const
      hq_sq_int h1sq
    have hr := hcs.2
    simp only [abs_one, mul_one, one_pow, integral_cylMeasure_one, Real.sqrt_one] at hr
    exact le_trans hr (Real.sqrt_le_sqrt hq2_le |>.trans (by rw [Real.sqrt_sq hNq_nn]))
  have ha_le16 : |a| ≤ 1 / 16 := by
    have h1 : 1 ≤ max C_F 1 := le_max_right _ _
    have h2 : 4 ≤ (1 + L) ^ 2 :=
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (1 + L) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h16 : (16 : ℝ) ≤ 16 * max C_F 1 :=
      le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 16) h1
    have h3 : (16 : ℝ) ≤ 16 * max C_F 1 * (1 + L) ^ 2 := by
      calc (16 : ℝ) = 16 * 1 := by ring
        _ ≤ (16 * max C_F 1) * (1 + L) ^ 2 :=
          mul_le_mul h16 (by linarith) (by norm_num) (by positivity)
    exact le_trans ha (one_div_le_one_div_of_le (by norm_num) h3)
  have haF_bd : ∀ x : ℝ, |a * F x| ≤ 1 / 16 ∧ |a * deriv F x| ≤ 1 / 16 := by
    intro x
    have hCF1 : C_F ≤ max C_F 1 := le_max_left _ _
    have hpos : 0 < 16 * max C_F 1 * (1 + L) ^ 2 := by positivity
    have ha_mul : |a| * (C_F * (1 + L) ^ 2) ≤ 1 / 16 := by
      calc |a| * (C_F * (1 + L) ^ 2)
          ≤ (1 / (16 * max C_F 1 * (1 + L) ^ 2)) * (max C_F 1 * (1 + L) ^ 2) :=
            mul_le_mul ha (mul_le_mul_of_nonneg_right hCF1 (by positivity))
              (by positivity) (by positivity)
        _ = 1 / 16 := by field_simp [(by positivity : 0 < max C_F 1), (by positivity : 0 < 1 + L)]
    have ha_mul' : |a| * (C_F * (1 + L)) ≤ 1 / 16 := by
      have h1L : 1 + L ≤ (1 + L) ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_right (by linarith) (by linarith)
      exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1L hCF) (abs_nonneg _))
        ha_mul
    refine ⟨?_, ?_⟩
    · rw [abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hF_bd x).1 (abs_nonneg _)) ha_mul
    · rw [abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hF_bd x).2 (abs_nonneg _)) ha_mul'
  let g_lin_zero : ℝ → ℝ := fun x => a * (sec08H x * B x - 2 * x * deriv B x)
  have hg_lin_eq0 : (∫ p : Sec07CylModel, g_lin_zero p.2 ∂cylMeasure) = 0 := by
    let φ : ℝ → ℝ := fun x => sec08H x * B x - 2 * x * deriv B x
    have hφ_supp : ∀ x : ℝ, R + 1 ≤ |x| → φ x = 0 := fun x hx => by
      have hxR : R ≤ |x| := by linarith
      dsimp only [φ]; rw [hB_supp x hxR, hderiv_supp hB hB_supp x hx, mul_zero, mul_zero, sub_zero]
    have hφ_cont : Continuous φ := by
      have hBc := hB.continuous; have hBdc := hB.continuous_deriv (by simp)
      have hHc : Continuous sec08H := by unfold sec08H; fun_prop
      exact (hHc.mul hBc).sub ((continuous_const.mul continuous_id).mul hBdc)
    obtain ⟨Mφ, hMφ_nn, hMφ⟩ :=
      sec08_bounded_of_compactSupp hφ_cont (by linarith : 0 < R + 1) hφ_supp
    have hφ_int_cyl : Integrable (fun p : Sec07CylModel => φ p.2) cylMeasure :=
      sec08_cylMeasure_integrable_of_bounded (hφ_cont.comp continuous_snd) fun p => hMφ p.2
    have h1D_int : Integrable (fun x : ℝ => φ x * dens x) volume := by
      refine (sec08_rfGaussianDensity_integrable.const_mul Mφ).mono'
        (hφ_cont.mul sec08_rfGaussianDensity_continuous).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_nonneg x)]
      exact mul_le_mul_of_nonneg_right (hMφ x)
        (DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_nonneg x)
    have hpos_int : Integrable (fun x : ℝ => (φ x + Mφ) * dens x) volume :=
      (h1D_int.add (sec08_rfGaussianDensity_integrable.const_mul Mφ)).congr
        (Filter.Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; ring)
    have hpos_cyl := integral_cylMeasure_axial_nonneg (fun x => φ x + Mφ)
      (hφ_cont.add continuous_const).measurable
      (fun y => by linarith [(abs_le.mp (hMφ y)).1]) hpos_int
    rw [integral_add hφ_int_cyl (integrable_const Mφ), integral_const, Measure.real_def] at hpos_cyl
    have hcm1 : cylMeasure.real Set.univ = 1 := by
      have h1 := integral_cylMeasure_one
      rwa [integral_const, smul_eq_mul, mul_one] at h1
    rw [Measure.real_def] at hcm1
    rw [hcm1, smul_eq_mul, one_mul] at hpos_cyl
    rw [DifferentialGeometry.Analysis.Gaussian.integral_rfGaussian_eq_integral_density] at hpos_cyl
    have hadd_1D : (∫ x : ℝ, (φ x + Mφ) *
          DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity x) =
        (∫ x : ℝ, φ x * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity x) +
          Mφ * (∫ x : ℝ, DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity x) := by
      have hfn : (fun x : ℝ => (φ x + Mφ) *
            DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity x) =
          fun x => φ x * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity x +
            Mφ * DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity x := by
        funext x; ring
      rw [hfn, integral_add h1D_int (sec08_rfGaussianDensity_integrable.const_mul Mφ),
        integral_const_mul]
    rw [hadd_1D, sec08_integral_rfGaussianDensity, mul_one,
      sec08_gaussian_ibp_H_mul hR_pos B hB hB_supp, zero_add] at hpos_cyl
    have hφ_cyl0 : (∫ p : Sec07CylModel, φ p.2 ∂cylMeasure) = 0 := by linarith
    have hfn : (fun p : Sec07CylModel => g_lin_zero p.2) = fun p => a * φ p.2 := rfl
    rw [hfn, integral_const_mul, hφ_cyl0, mul_zero]
  let tailWeight : ℝ → ℝ := fun x => if L ≤ |x| then (1 + x ^ 2) else 0
  have htail_sq_int : Integrable (fun p : Sec07CylModel => tailWeight p.2 ^ 2) cylMeasure := by
    refine (integrable_const (1 : ℝ) |>.add ((integrable_cylMeasure_x_sq.const_mul 2).add
      integrable_cylMeasure_x_four)).mono' ?_ ?_
    · have hm : Measurable tailWeight :=
        Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
          (measurable_const.add (measurable_id.pow_const 2)) measurable_const
      exact (hm.pow_const 2).comp continuous_snd.measurable |>.aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [tailWeight, Pi.add_apply]
      split_ifs
      · ring_nf; linarith
      · norm_num; positivity
  have htail_sq_le : (∫ p : Sec07CylModel, tailWeight p.2 ^ 2 ∂cylMeasure) ≤
      (4 * Real.pi) ^ (-(1 : ℝ) / 2) * K_tail * Real.exp (-3 * L ^ 2 / 16) := by
    have h1D : Integrable (fun y : ℝ => tailWeight y ^ 2 * dens y) volume := by
      refine ((hK_tail_int.const_mul ((4 * Real.pi) ^ (-(1 : ℝ) / 2) *
          Real.exp (-3 * L ^ 2 / 16)))).mono' ?_ ?_
      · have hm : Measurable tailWeight :=
          Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
            (measurable_const.add (measurable_id.pow_const 2)) measurable_const
        exact ((hm.pow_const 2).mul
          sec08_rfGaussianDensity_continuous.measurable).aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
          (DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_nonneg y))]
        dsimp only [tailWeight]
        split_ifs with hy
        · rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]
          have hexp : Real.exp (-(1 / 4 : ℝ) * y ^ 2) ≤ Real.exp (-3 * L ^ 2 / 16) *
              Real.exp (-(1 / 16 : ℝ) * y ^ 2) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hy2 : L ^ 2 ≤ y ^ 2 := by rw [← sq_abs y]; exact sq_le_sq' (by linarith) hy
            linarith
          have hc : (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2) ≤
              (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.exp (-3 * L ^ 2 / 16) *
                Real.exp (-(1 / 16 : ℝ) * y ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
          calc (1 + y ^ 2) ^ 2 *
                  ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2))
              ≤ (1 + y ^ 2) ^ 2 * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) *
                  (Real.exp (-3 * L ^ 2 / 16) * Real.exp (-(1 / 16 : ℝ) * y ^ 2))) :=
                mul_le_mul_of_nonneg_left hc (by positivity)
            _ = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-3 * L ^ 2 / 16) *
                  ((1 + y ^ 2) ^ 2 * Real.exp (-(1 / 16 : ℝ) * y ^ 2)) := by ring
        · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
          positivity
    rw [integral_cylMeasure_axial_nonneg (fun x => tailWeight x ^ 2) (by
        have hm : Measurable tailWeight :=
          Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
            (measurable_const.add (measurable_id.pow_const 2)) measurable_const
        exact hm.pow_const 2) (fun _ => sq_nonneg _) h1D,
      DifferentialGeometry.Analysis.Gaussian.integral_rfGaussian_eq_integral_density]
    have hm := integral_mono h1D (hK_tail_int.const_mul ((4 * Real.pi) ^ (-(1 : ℝ) / 2) *
      Real.exp (-3 * L ^ 2 / 16))) fun y => by
      dsimp only [tailWeight]
      split_ifs with hy
      · dsimp only [dens]
        rw [DifferentialGeometry.Analysis.Gaussian.rfGaussianDensity_eq]
        have hexp : Real.exp (-(1 / 4 : ℝ) * y ^ 2) ≤ Real.exp (-3 * L ^ 2 / 16) *
            Real.exp (-(1 / 16 : ℝ) * y ^ 2) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have hy2 : L ^ 2 ≤ y ^ 2 := by rw [← sq_abs y]; exact sq_le_sq' (by linarith) hy
          linarith
        calc (1 + y ^ 2) ^ 2 *
                ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * y ^ 2))
            ≤ (1 + y ^ 2) ^ 2 * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) *
                (Real.exp (-3 * L ^ 2 / 16) * Real.exp (-(1 / 16 : ℝ) * y ^ 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity))
                (by positivity)
          _ = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-3 * L ^ 2 / 16) *
                ((1 + y ^ 2) ^ 2 * Real.exp (-(1 / 16 : ℝ) * y ^ 2)) := by ring
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
        positivity
    rw [integral_const_mul] at hm
    convert hm using 1; ring
  -- Now bound `|j_A x - j_0 x + g_lin_zero x|` pointwise!
  let tailLin_pt : ℝ → ℝ := fun x =>
    |a| * (C_F + 6) * (1 + L) ^ 2 * tailWeight x * (|B x| + |deriv B x|)
  have hpt_main : ∀ x : ℝ, |j_A x - j_0 x + g_lin_zero x| ≤
      8 * q x ^ 2 + 2 * deriv q x ^ 2 +
      4 * |q x| * (a ^ 2 * (F x ^ 2 + deriv F x ^ 2) + |B x| + |deriv B x|) +
      tailLin_pt x +
      18 * (a ^ 2 * F x ^ 2 * |B x| + B x ^ 2 + deriv B x ^ 2) := fun x =>
    sec08_axial_general_pointwise hL hCF F B q hF hB hF_eq hF_bd hB_sm hq_sm haF_bd x
  have hF_sq_bound : ∀ x : ℝ, F x ^ 2 + deriv F x ^ 2 ≤ 2 * C_F ^ 2 * (1 + L) ^ 4 := fun x => by
    have h1 := (hF_bd x).1
    have h1L' : 1 + L ≤ (1 + L) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_right (by linarith) (by linarith)
    have h2 : |deriv F x| ≤ C_F * (1 + L) ^ 2 :=
      le_trans (hF_bd x).2 (mul_le_mul_of_nonneg_left h1L' hCF)
    rw [← sq_abs (F x), ← sq_abs (deriv F x)]
    have hsq1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith only [hsq1, hsq2, show (C_F * (1 + L) ^ 2) ^ 2 = C_F ^ 2 * (1 + L) ^ 4 by ring]
  let rhs_pt : Sec07CylModel → ℝ := fun p =>
    (18 * C_F ^ 2 * (1 + L) ^ 4) * (a ^ 2 * |q p.2| + a ^ 2 * |B p.2|) +
    20 * (q p.2 ^ 2 + deriv q p.2 ^ 2 + B p.2 ^ 2 + deriv B p.2 ^ 2) +
    tailLin_pt p.2
  have hpt_cyl : ∀ p : Sec07CylModel, |j_A p.2 - j_0 p.2 + g_lin_zero p.2| ≤ rhs_pt p := by
    intro p
    have h1 := hpt_main p.2
    have h2 : 4 * |q p.2| * (a ^ 2 * (F p.2 ^ 2 + deriv F p.2 ^ 2) + |B p.2| + |deriv B p.2|) ≤
        18 * C_F ^ 2 * (1 + L) ^ 4 * (a ^ 2 * |q p.2|) +
          2 * (q p.2 ^ 2 + B p.2 ^ 2 + deriv B p.2 ^ 2 + q p.2 ^ 2) := by
      have hF2 := hF_sq_bound p.2
      have haq : 4 * |q p.2| * (a ^ 2 * (F p.2 ^ 2 + deriv F p.2 ^ 2)) ≤
          18 * C_F ^ 2 * (1 + L) ^ 4 * (a ^ 2 * |q p.2|) := by
        have h_nonneg : 0 ≤ C_F ^ 2 * (1 + L) ^ 4 * (a ^ 2 * |q p.2|) := by positivity
        calc 4 * |q p.2| * (a ^ 2 * (F p.2 ^ 2 + deriv F p.2 ^ 2))
            ≤ 4 * |q p.2| * (a ^ 2 * (2 * C_F ^ 2 * (1 + L) ^ 4)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF2 (sq_nonneg _))
                (by positivity)
          _ = 8 * (C_F ^ 2 * (1 + L) ^ 4 * (a ^ 2 * |q p.2|)) := by ring
          _ ≤ 18 * (C_F ^ 2 * (1 + L) ^ 4 * (a ^ 2 * |q p.2|)) := by linarith only [h_nonneg]
          _ = 18 * C_F ^ 2 * (1 + L) ^ 4 * (a ^ 2 * |q p.2|) := by ring
      have hqB : 4 * |q p.2| * (|B p.2| + |deriv B p.2|) ≤
          2 * (q p.2 ^ 2 + B p.2 ^ 2 + deriv B p.2 ^ 2 + q p.2 ^ 2) := by
        have hb1 := sec08_two_abs_mul_le (q p.2) (B p.2)
        have hb2 := sec08_two_abs_mul_le (q p.2) (deriv B p.2)
        linarith only [hb1, hb2]
      linarith only [haq, hqB]
    have h3 : 18 * (a ^ 2 * F p.2 ^ 2 * |B p.2|) ≤
        18 * C_F ^ 2 * (1 + L) ^ 4 * (a ^ 2 * |B p.2|) := by
      have hF1 := pow_le_pow_left₀ (abs_nonneg _) (hF_bd p.2).1 2
      rw [sq_abs] at hF1
      calc 18 * (a ^ 2 * F p.2 ^ 2 * |B p.2|)
          ≤ 18 * (a ^ 2 * (C_F * (1 + L) ^ 2) ^ 2 * |B p.2|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hF1 (sq_nonneg _)) (abs_nonneg _)) (by norm_num)
        _ = 18 * C_F ^ 2 * (1 + L) ^ 4 * (a ^ 2 * |B p.2|) := by ring
    dsimp only [rhs_pt]
    linarith only [h1, h2, h3, sq_nonneg (q p.2), sq_nonneg (deriv q p.2),
      sq_nonneg (B p.2), sq_nonneg (deriv B p.2)]
  have hg_lin_int : Integrable (fun p : Sec07CylModel => g_lin_zero p.2) cylMeasure := by
    let φ : ℝ → ℝ := fun x => sec08H x * B x - 2 * x * deriv B x
    have hφ_supp : ∀ x : ℝ, R + 1 ≤ |x| → φ x = 0 := fun x hx => by
      have hxR : R ≤ |x| := by linarith
      dsimp only [φ]; rw [hB_supp x hxR, hderiv_supp hB hB_supp x hx, mul_zero, mul_zero, sub_zero]
    have hφ_cont : Continuous φ := by
      have hBc := hB.continuous; have hBdc := hB.continuous_deriv (by simp)
      have hHc : Continuous sec08H := by unfold sec08H; fun_prop
      exact (hHc.mul hBc).sub ((continuous_const.mul continuous_id).mul hBdc)
    obtain ⟨Mφ, _, hMφ⟩ := sec08_bounded_of_compactSupp hφ_cont (by linarith : 0 < R + 1) hφ_supp
    exact (sec08_cylMeasure_integrable_of_bounded (hφ_cont.comp continuous_snd)
      fun p => hMφ p.2).const_mul a
  have hB_abs_int : Integrable (fun p : Sec07CylModel => |B p.2|) cylMeasure := by
    obtain ⟨MB, _, hMB⟩ := sec08_bounded_of_compactSupp hB.continuous hR_pos hB_supp
    exact sec08_cylMeasure_integrable_of_bounded (hB.continuous.abs.comp continuous_snd)
      fun p => by simpa [abs_abs] using hMB p.2
  have hq_abs_int : Integrable (fun p : Sec07CylModel => |q p.2|) cylMeasure := by
    obtain ⟨Mq, _, hMq⟩ := sec08_bounded_of_compactSupp hq.continuous hR_pos hq_supp
    exact sec08_cylMeasure_integrable_of_bounded (hq.continuous.abs.comp continuous_snd)
      fun p => by simpa [abs_abs] using hMq p.2
  have htw_meas : Measurable tailWeight :=
    Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
      (measurable_const.add (measurable_id.pow_const 2)) measurable_const
  have htail_B_cs := sec08_cylMeasure_axial_cauchySchwarz htw_meas hB.continuous.measurable
    htail_sq_int hB_sq_int
  have htail_Bd_cs := sec08_cylMeasure_axial_cauchySchwarz htw_meas
    (hB.continuous_deriv (by simp)).measurable htail_sq_int hBd_sq_int
  have htail_lin_int : Integrable (fun p : Sec07CylModel => tailLin_pt p.2) cylMeasure := by
    have hfun : (fun p : Sec07CylModel => tailLin_pt p.2) =
        fun p => (|a| * (C_F + 6) * (1 + L) ^ 2) *
          (|tailWeight p.2| * |B p.2| + |tailWeight p.2| * |deriv B p.2|) := by
      funext p; dsimp only [tailLin_pt]
      have htw_nn : 0 ≤ tailWeight p.2 := by dsimp only [tailWeight]; split_ifs <;> positivity
      rw [abs_of_nonneg htw_nn]; ring
    rw [hfun]
    exact (htail_B_cs.1.add htail_Bd_cs.1).const_mul _
  have hrhs_int : Integrable rhs_pt cylMeasure := by
    dsimp only [rhs_pt]
    exact ((((hq_abs_int.const_mul (a ^ 2)).add (hB_abs_int.const_mul (a ^ 2))).const_mul _).add
      ((((hq_sq_int.add hqd_sq_int).add hB_sq_int).add hBd_sq_int).const_mul 20)).add
      htail_lin_int
  have hrhs_bd : (∫ p : Sec07CylModel, rhs_pt p ∂cylMeasure) ≤ K_mid * (1 + L) ^ 4 *
      (a ^ 2 * N_ax + N_ax ^ 2 + |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) := by
    have hI1 : ∫ p : Sec07CylModel,
        (18 * C_F ^ 2 * (1 + L) ^ 4) * (a ^ 2 * |q p.2| + a ^ 2 * |B p.2|) ∂cylMeasure ≤
        18 * C_F ^ 2 * (1 + L) ^ 4 * (a ^ 2 * N_ax) := by
      rw [integral_const_mul, integral_add (hq_abs_int.const_mul _) (hB_abs_int.const_mul _),
        integral_const_mul, integral_const_mul]
      have hsum : a ^ 2 * (∫ p : Sec07CylModel, |q p.2| ∂cylMeasure) +
          a ^ 2 * (∫ p : Sec07CylModel, |B p.2| ∂cylMeasure) ≤ a ^ 2 * N_ax := by
        rw [hN_eq, add_comm NB Nq, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left hq_L1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hB_L1 (sq_nonneg _))
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    have hI2 : ∫ p : Sec07CylModel,
        20 * (q p.2 ^ 2 + deriv q p.2 ^ 2 + B p.2 ^ 2 + deriv B p.2 ^ 2) ∂cylMeasure ≤
        20 * (2 * N_ax ^ 2) := by
      have hq12 : Integrable (fun p : Sec07CylModel => q p.2 ^ 2 + deriv q p.2 ^ 2) cylMeasure :=
        hq_sq_int.add hqd_sq_int
      have hq123 : Integrable (fun p : Sec07CylModel =>
          q p.2 ^ 2 + deriv q p.2 ^ 2 + B p.2 ^ 2) cylMeasure := hq12.add hB_sq_int
      rw [integral_const_mul, integral_add hq123 hBd_sq_int, integral_add hq12 hB_sq_int,
        integral_add hq_sq_int hqd_sq_int]
      have hsum : (∫ p : Sec07CylModel, q p.2 ^ 2 ∂cylMeasure) +
          (∫ p : Sec07CylModel, deriv q p.2 ^ 2 ∂cylMeasure) +
          (∫ p : Sec07CylModel, B p.2 ^ 2 ∂cylMeasure) +
          (∫ p : Sec07CylModel, deriv B p.2 ^ 2 ∂cylMeasure) ≤ 2 * (NB ^ 2 + Nq ^ 2) := by
        linarith only [hB2_le, hBd2_le, hq2_le, hqd2_le]
      have hNsq : NB ^ 2 + Nq ^ 2 ≤ N_ax ^ 2 := by
        rw [hN_eq]
        linarith only [mul_nonneg hNB_nn hNq_nn,
          show (NB + Nq) ^ 2 = NB ^ 2 + 2 * (NB * Nq) + Nq ^ 2 by ring]
      linarith only [hsum, hNsq]
    have hI3 : ∫ p : Sec07CylModel, tailLin_pt p.2 ∂cylMeasure ≤
        (4 * Real.pi) ^ (-(1 : ℝ) / 2) * K_tail * (C_F + 6) ^ 2 * (1 + L) ^ 4 *
          (|a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) + N_ax ^ 2 := by
      have hfun : (fun p : Sec07CylModel => tailLin_pt p.2) =
          fun p => (|a| * (C_F + 6) * (1 + L) ^ 2) *
            (|tailWeight p.2| * |B p.2| + |tailWeight p.2| * |deriv B p.2|) := by
        funext p; dsimp only [tailLin_pt]
        have htw_nn : 0 ≤ tailWeight p.2 := by dsimp only [tailWeight]; split_ifs <;> positivity
        rw [abs_of_nonneg htw_nn]; ring
      rw [hfun, integral_const_mul, integral_add htail_B_cs.1 htail_Bd_cs.1]
      let E_tw : ℝ := Real.sqrt (∫ p : Sec07CylModel, tailWeight p.2 ^ 2 ∂cylMeasure)
      have hE_sq : E_tw ^ 2 ≤
          (4 * Real.pi) ^ (-(1 : ℝ) / 2) * K_tail * Real.exp (-3 * L ^ 2 / 16) := by
        rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]; exact htail_sq_le
      have hB_rt : Real.sqrt (∫ p : Sec07CylModel, B p.2 ^ 2 ∂cylMeasure) ≤ NB := by
        have := Real.sqrt_le_sqrt hB2_le; rwa [Real.sqrt_sq hNB_nn] at this
      have hBd_rt : Real.sqrt (∫ p : Sec07CylModel, deriv B p.2 ^ 2 ∂cylMeasure) ≤ NB := by
        have := Real.sqrt_le_sqrt hBd2_le; rwa [Real.sqrt_sq hNB_nn] at this
      have hsum_cs : (∫ p : Sec07CylModel, |tailWeight p.2| * |B p.2| ∂cylMeasure) +
          (∫ p : Sec07CylModel, |tailWeight p.2| * |deriv B p.2| ∂cylMeasure) ≤
          2 * E_tw * NB := by
        have hE_nn : 0 ≤ E_tw := Real.sqrt_nonneg _
        have hm1 : E_tw * Real.sqrt (∫ p : Sec07CylModel, B p.2 ^ 2 ∂cylMeasure) ≤ E_tw * NB :=
          mul_le_mul_of_nonneg_left hB_rt hE_nn
        have hm2 : E_tw * Real.sqrt (∫ p : Sec07CylModel, deriv B p.2 ^ 2 ∂cylMeasure) ≤
            E_tw * NB := mul_le_mul_of_nonneg_left hBd_rt hE_nn
        linarith only [htail_B_cs.2, htail_Bd_cs.2, hm1, hm2]
      have hprod_bd : |a| * (C_F + 6) * (1 + L) ^ 2 * (2 * E_tw * NB) ≤
          (4 * Real.pi) ^ (-(1 : ℝ) / 2) * K_tail * (C_F + 6) ^ 2 * (1 + L) ^ 4 *
            (a ^ 2 * Real.exp (-3 * L ^ 2 / 16)) + NB ^ 2 := by
        have ham : 2 * (|a| * (C_F + 6) * (1 + L) ^ 2 * E_tw) * NB ≤
            (|a| * (C_F + 6) * (1 + L) ^ 2 * E_tw) ^ 2 + NB ^ 2 := by
          linarith only [sq_nonneg (|a| * (C_F + 6) * (1 + L) ^ 2 * E_tw - NB)]
        have hsq_e : (|a| * (C_F + 6) * (1 + L) ^ 2 * E_tw) ^ 2 ≤
            (4 * Real.pi) ^ (-(1 : ℝ) / 2) * K_tail * (C_F + 6) ^ 2 * (1 + L) ^ 4 *
              (a ^ 2 * Real.exp (-3 * L ^ 2 / 16)) := by
          calc (|a| * (C_F + 6) * (1 + L) ^ 2 * E_tw) ^ 2
              = a ^ 2 * (C_F + 6) ^ 2 * (1 + L) ^ 4 * E_tw ^ 2 := by rw [← sq_abs a]; ring
            _ ≤ a ^ 2 * (C_F + 6) ^ 2 * (1 + L) ^ 4 *
                  ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * K_tail * Real.exp (-3 * L ^ 2 / 16)) :=
                mul_le_mul_of_nonneg_left hE_sq (by positivity)
            _ = _ := by ring
        linarith only [ham, hsq_e,
          show |a| * (C_F + 6) * (1 + L) ^ 2 * (2 * E_tw * NB) =
            2 * (|a| * (C_F + 6) * (1 + L) ^ 2 * E_tw) * NB by ring]
      have hexp_le : a ^ 2 * Real.exp (-3 * L ^ 2 / 16) ≤
          |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8) := by
        have ha2 : a ^ 2 ≤ |a| := by
          rw [← sq_abs a, sq]
          exact (mul_le_mul_of_nonneg_left (le_trans ha_le16 (by norm_num))
            (abs_nonneg _)).trans_eq (mul_one _)
        have he : Real.exp (-3 * L ^ 2 / 16) ≤ Real.exp (-L ^ 2 / 8) := by
          apply Real.exp_le_exp.mpr; linarith only [sq_nonneg L]
        have h1L : 1 ≤ (1 + L) ^ 2 :=
          calc (1 : ℝ) = 1 ^ 2 := by norm_num
            _ ≤ (1 + L) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
        calc a ^ 2 * Real.exp (-3 * L ^ 2 / 16)
            ≤ |a| * Real.exp (-L ^ 2 / 8) := mul_le_mul ha2 he (Real.exp_pos _).le (abs_nonneg _)
          _ ≤ |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left (Real.exp_pos _).le h1L) (abs_nonneg _)
      have hNB_le : NB ^ 2 ≤ N_ax ^ 2 := by
        rw [hN_eq]
        linarith only [mul_nonneg hNB_nn hNq_nn, sq_nonneg Nq,
          show (NB + Nq) ^ 2 = NB ^ 2 + 2 * (NB * Nq) + Nq ^ 2 by ring]
      calc (|a| * (C_F + 6) * (1 + L) ^ 2) *
            ((∫ p : Sec07CylModel, |tailWeight p.2| * |B p.2| ∂cylMeasure) +
             (∫ p : Sec07CylModel, |tailWeight p.2| * |deriv B p.2| ∂cylMeasure))
          ≤ (|a| * (C_F + 6) * (1 + L) ^ 2) * (2 * E_tw * NB) :=
            mul_le_mul_of_nonneg_left hsum_cs (by positivity)
        _ ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * K_tail * (C_F + 6) ^ 2 * (1 + L) ^ 4 *
              (a ^ 2 * Real.exp (-3 * L ^ 2 / 16)) + NB ^ 2 := hprod_bd
        _ ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * K_tail * (C_F + 6) ^ 2 * (1 + L) ^ 4 *
              (|a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) + N_ax ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hNB_le
    dsimp only [rhs_pt]
    have hint1 : Integrable (fun p : Sec07CylModel =>
        18 * C_F ^ 2 * (1 + L) ^ 4 * (a ^ 2 * |q p.2| + a ^ 2 * |B p.2|)) cylMeasure :=
      ((hq_abs_int.const_mul (a ^ 2)).add (hB_abs_int.const_mul (a ^ 2))).const_mul _
    have hint2 : Integrable (fun p : Sec07CylModel =>
        20 * (q p.2 ^ 2 + deriv q p.2 ^ 2 + B p.2 ^ 2 + deriv B p.2 ^ 2)) cylMeasure :=
      (((hq_sq_int.add hqd_sq_int).add hB_sq_int).add hBd_sq_int).const_mul 20
    have hint12 : Integrable (fun p : Sec07CylModel =>
        18 * C_F ^ 2 * (1 + L) ^ 4 * (a ^ 2 * |q p.2| + a ^ 2 * |B p.2|) +
          20 * (q p.2 ^ 2 + deriv q p.2 ^ 2 + B p.2 ^ 2 + deriv B p.2 ^ 2)) cylMeasure :=
      hint1.add hint2
    rw [integral_add hint12 htail_lin_int, integral_add hint1 hint2]
    dsimp only [K_mid]
    exact sec08_hrhs_combine hCF (mul_nonneg (by positivity) hK_tail_nn)
      (one_le_pow₀ (by linarith)) (sq_nonneg a) (add_nonneg hNB_nn hNq_nn) (by positivity)
      hI1 hI2 hI3
  have hdiff_bd : |(Gq.theta - modelWQuot Gq (axialMet A hA) (axialPot Gq.c A q) +
        (Gq.theta - 1) * (modelMassQuot Gq (axialMet A hA) (axialPot Gq.c A q) - 1)) -
      (Gq.theta - modelWQuot Gq (axialMet (fun x => a * F x) (hF.const_smul a))
        (axialPot Gq.c (fun x => a * F x) (fun _ => 0)))| ≤ K_mid * (1 + L) ^ 4 *
      (a ^ 2 * N_ax + N_ax ^ 2 + |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) := by
    rw [hdiff_eq]
    have hsub_j : Integrable (fun p : Sec07CylModel => j_A p.2 - j_0 p.2) cylMeasure :=
      hj_A_int.sub hj_0_int
    have h0_eq : ∫ p : Sec07CylModel, (j_A p.2 - j_0 p.2) ∂cylMeasure =
        ∫ p : Sec07CylModel, (j_A p.2 - j_0 p.2 + g_lin_zero p.2) ∂cylMeasure := by
      rw [integral_add hsub_j hg_lin_int, hg_lin_eq0, add_zero]
    rw [h0_eq]
    calc |∫ p : Sec07CylModel, (j_A p.2 - j_0 p.2 + g_lin_zero p.2) ∂cylMeasure|
        ≤ ∫ p : Sec07CylModel, ‖j_A p.2 - j_0 p.2 + g_lin_zero p.2‖ ∂cylMeasure := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ p : Sec07CylModel, rhs_pt p ∂cylMeasure := by
          refine integral_mono (hsub_j.add hg_lin_int).norm hrhs_int fun p => ?_
          rw [Real.norm_eq_abs]; exact hpt_cyl p
      _ ≤ _ := hrhs_bd
  exact hdiff_bd

/-- Unconditional general axial `lem:cubic-taylor` (`paper/generic-type-i.tex:3805-3886`):
for a compactly supported cutoff `F` of `sec08H` on `|x| ≤ L` and arbitrary compactly supported
smooth axial residuals `B` (metric warp residual `ζ_ax = B g_S`) and `q` (potential residual)
with `A = a F + B`, `f = c + x^2/4 + A + q`, `|B| ≤ 1/8`, `|q| ≤ 1/8`, `|a| ≤ δ(L,C_F)`,
both the quotient mass/W combination and the residual norms satisfy the exact quadratic-plus-cubic
Taylor estimate with `N_ax = ‖B‖_{H^1(μ)} + ‖q‖_{H^1(μ)}`. -/
theorem lem_cubic_taylor_quotient_axial_general (Gq : CylDeckGroup.{u}) {L R C_F : ℝ}
    (hL : 1 ≤ L) (hLR : L + 1 ≤ R) (hCF : 0 ≤ C_F) (F B q : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B) (hq : ContDiff ℝ ∞ q)
    (hF_eq : ∀ x : ℝ, |x| ≤ L → F x = sec08H x)
    (hF_supp : ∀ x : ℝ, L + 1 ≤ |x| → F x = 0)
    (hF_bd : ∀ x : ℝ, |F x| ≤ C_F * (1 + L) ^ 2 ∧ |deriv F x| ≤ C_F * (1 + L))
    (hB_supp : ∀ x : ℝ, R ≤ |x| → B x = 0)
    (hq_supp : ∀ x : ℝ, R ≤ |x| → q x = 0)
    (hB_sm : ∀ x : ℝ, |B x| ≤ 1 / 8)
    (hq_sm : ∀ x : ℝ, |q x| ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, |a| ≤ 1 / (16 * max C_F 1 * (1 + L) ^ 2) →
      let A : ℝ → ℝ := fun x => a * F x + B x
      let hA : ContDiff ℝ ∞ A := (hF.const_smul a).add hB
      let N_ax : ℝ :=
        Real.sqrt (∫ p : Sec07CylModel, B p.2 ^ 2 + deriv B p.2 ^ 2 ∂cylMeasure) +
          Real.sqrt (∫ p : Sec07CylModel, q p.2 ^ 2 + deriv q p.2 ^ 2 ∂cylMeasure)
      |Gq.theta - modelWQuot Gq (axialMet A hA) (axialPot Gq.c A q) +
          (Gq.theta - 1) *
            (modelMassQuot Gq (axialMet A hA) (axialPot Gq.c A q) - 1) -
          (32 / 3 : ℝ) * a ^ 3| ≤
        C * (1 + L) ^ 4 * (a ^ 4 + a ^ 2 * N_ax + N_ax ^ 2 +
          |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) := by
  obtain ⟨C0, hC0_pos, h_pure⟩ := lem_cubic_taylor_quotient_axial Gq hL hCF F hF hF_eq hF_supp hF_bd
  let K_tail : ℝ := ∫ y : ℝ, (1 + y ^ 2) ^ 2 * Real.exp (-(1 / 16 : ℝ) * y ^ 2)
  let K_mid : ℝ :=
    400 * (C_F + 1) ^ 2 + (4 * Real.pi) ^ (-(1 : ℝ) / 2) * K_tail * (C_F + 6) ^ 2 + 400
  let C_rem : ℝ := 2 * max C0 K_mid
  have hC_pos : 0 < C_rem := by positivity
  refine ⟨C_rem, hC_pos, fun a ha => ?_⟩
  intro A hA N_ax
  have hpure_a := (h_pure a ha).2
  have hdiff_bd := sec08_axial_general_diff_bd Gq hL hLR hCF F B q hF hB hq hF_eq hF_supp hF_bd
    hB_supp hq_supp hB_sm hq_sm ha
  have hNB_nn : 0 ≤ Real.sqrt (∫ p : Sec07CylModel, B p.2 ^ 2 + deriv B p.2 ^ 2 ∂cylMeasure) :=
    Real.sqrt_nonneg _
  have hNq_nn : 0 ≤ Real.sqrt (∫ p : Sec07CylModel, q p.2 ^ 2 + deriv q p.2 ^ 2 ∂cylMeasure) :=
    Real.sqrt_nonneg _
  have htri_final := abs_sub
    (Gq.theta - modelWQuot Gq (axialMet (fun x => a * F x) (hF.const_smul a))
      (axialPot Gq.c (fun x => a * F x) (fun _ => 0)) - (32 / 3 : ℝ) * a ^ 3)
    ((Gq.theta - modelWQuot Gq (axialMet (fun x => a * F x) (hF.const_smul a))
      (axialPot Gq.c (fun x => a * F x) (fun _ => 0))) -
     (Gq.theta - modelWQuot Gq (axialMet A hA) (axialPot Gq.c A q) +
        (Gq.theta - 1) * (modelMassQuot Gq (axialMet A hA) (axialPot Gq.c A q) - 1)))
  have h1L4 : 1 ≤ (1 + L) ^ 4 := one_le_pow₀ (by linarith)
  have hC0_le : C0 ≤ C_rem / 2 := by
    have h1 := le_max_left C0 K_mid
    dsimp only [C_rem, K_mid] at *
    linarith only [h1]
  have hK_le : K_mid ≤ C_rem / 2 := by
    have h1 := le_max_right C0 K_mid
    dsimp only [C_rem, K_mid] at *
    linarith only [h1]
  have hpure_le : C0 * (a ^ 4 + |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) ≤
      (C_rem / 2) * (1 + L) ^ 4 * (a ^ 4 + |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) :=
    mul_le_mul_of_nonneg_right
      (le_trans hC0_le (le_mul_of_one_le_right (by positivity) h1L4)) (by positivity)
  have hdiff_le : K_mid * (1 + L) ^ 4 *
        (a ^ 2 * N_ax + N_ax ^ 2 + |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) ≤
      (C_rem / 2) * (1 + L) ^ 4 *
        (a ^ 2 * N_ax + N_ax ^ 2 + |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le (by positivity))
      (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg hNB_nn hNq_nn)) (sq_nonneg _))
        (by positivity))
  have hcomb : |Gq.theta - modelWQuot Gq (axialMet A hA) (axialPot Gq.c A q) +
      (Gq.theta - 1) * (modelMassQuot Gq (axialMet A hA) (axialPot Gq.c A q) - 1) -
      (32 / 3 : ℝ) * a ^ 3| ≤
      (C_rem / 2) * (1 + L) ^ 4 * (a ^ 4 + |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) +
      (C_rem / 2) * (1 + L) ^ 4 *
        (a ^ 2 * N_ax + N_ax ^ 2 + |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) := by
    have hdiff_sym : |(Gq.theta - modelWQuot Gq (axialMet (fun x => a * F x) (hF.const_smul a))
          (axialPot Gq.c (fun x => a * F x) (fun _ => 0))) -
        (Gq.theta - modelWQuot Gq (axialMet A hA) (axialPot Gq.c A q) +
          (Gq.theta - 1) * (modelMassQuot Gq (axialMet A hA) (axialPot Gq.c A q) - 1))| ≤
        K_mid * (1 + L) ^ 4 *
          (a ^ 2 * N_ax + N_ax ^ 2 + |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) := by
      rw [abs_sub_comm]; exact hdiff_bd
    have htri_eq : |Gq.theta - modelWQuot Gq (axialMet A hA) (axialPot Gq.c A q) +
        (Gq.theta - 1) * (modelMassQuot Gq (axialMet A hA) (axialPot Gq.c A q) - 1) -
        (32 / 3 : ℝ) * a ^ 3| =
        |(Gq.theta - modelWQuot Gq (axialMet (fun x => a * F x) (hF.const_smul a))
          (axialPot Gq.c (fun x => a * F x) (fun _ => 0)) - (32 / 3 : ℝ) * a ^ 3) -
        ((Gq.theta - modelWQuot Gq (axialMet (fun x => a * F x) (hF.const_smul a))
          (axialPot Gq.c (fun x => a * F x) (fun _ => 0))) -
         (Gq.theta - modelWQuot Gq (axialMet A hA) (axialPot Gq.c A q) +
          (Gq.theta - 1) * (modelMassQuot Gq (axialMet A hA) (axialPot Gq.c A q) - 1)))| := by
      congr 1; ring
    rw [htri_eq]
    exact le_trans htri_final (add_le_add (le_trans hpure_a hpure_le) (le_trans hdiff_sym hdiff_le))
  calc |Gq.theta - modelWQuot Gq (axialMet A hA) (axialPot Gq.c A q) +
        (Gq.theta - 1) * (modelMassQuot Gq (axialMet A hA) (axialPot Gq.c A q) - 1) -
        (32 / 3 : ℝ) * a ^ 3|
      ≤ (C_rem / 2) * (1 + L) ^ 4 * (a ^ 4 + |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) +
          (C_rem / 2) * (1 + L) ^ 4 *
            (a ^ 2 * N_ax + N_ax ^ 2 + |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) := hcomb
    _ = C_rem * (1 + L) ^ 4 * (a ^ 4 / 2 + (a ^ 2 * N_ax) / 2 + N_ax ^ 2 / 2 +
          |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) := by ring
    _ ≤ C_rem * (1 + L) ^ 4 * (a ^ 4 + a ^ 2 * N_ax + N_ax ^ 2 +
          |a| * (1 + L) ^ 2 * Real.exp (-L ^ 2 / 8)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have ha4 : 0 ≤ a ^ 4 := by positivity
        have haN : 0 ≤ a ^ 2 * N_ax := mul_nonneg (sq_nonneg _) (add_nonneg hNB_nn hNq_nn)
        have hN2 : 0 ≤ N_ax ^ 2 := sq_nonneg _
        linarith only [ha4, haN, hN2]


/-- Pure Riemannian-calculus input on the `c = 0` product cover `Sec07CylModel` (NOT a Sections 5--7
PDE input): the 3rd-order coordinate Taylor expansion of `metricScalarAt`, `normGradSqFun`, and
`riemannianVolumeMeasure` plus Gaussian integration by parts `D²J[(K,H), (ζ,q)] = 0` for
arbitrary compactly supported smooth `(G, F₀)`. -/
def Sec08GeneralCoverCubicTaylorInput : Prop :=
  ∃ δ0 C : ℝ, 0 < δ0 ∧ 2 ≤ C ∧
    ∀ (G : SmoothRiemannianMetric CylModelI Sec07CylModel) (F0 : Sec07CylModel → ℝ)
      (hF0 : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ F0) (R a : ℝ),
      1 ≤ R →
      CompactSupportMetricPerturbation G →
      CompactSupportPotentialPerturbation F0 0 →
      (∃ Kset : Set Sec07CylModel, IsCompact Kset ∧
        (∀ p : Sec07CylModel, p ∉ Kset → modelMetricPerturbation G p = 0) ∧
        (∀ p : Sec07CylModel, p ∉ Kset → modelPotentialError F0 0 p = 0) ∧
        Kset ⊆ {p : Sec07CylModel | |p.2| ≤ R}) →
      (∀ p : Sec07CylModel, |p.2| ≤ R →
        tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 2
          (fun p => modelMetricPerturbation G p) 2 p ≤ δ0 ∧
        scalarJetNormAt (I := CylModelI) (N := Sec07CylModel) cylMetric
          (modelPotentialError F0 0) (modelPotentialError_contMDiff F0 0 hF0) 2 p ≤ δ0) →
      (∀ p : Sec07CylModel, modelMetricPerturbation G p = a • modelK p + modelZeta G a p) →
      (∀ p : Sec07CylModel, modelPotentialError F0 0 p = a * modelH p + modelQ F0 0 a p) →
      (∫ p : Sec07CylModel,
        Tensor0SBundle.inner0S (I := CylModelI) (M := Sec07CylModel) cylMetric p 2
          (modelK p) (modelZeta G a p) ∂cylMeasure = 0) →
      |a| * R ^ 2 ≤ 1 →
      Integrable (fun p : Sec07CylModel =>
          1 * ((G.inner p) (gradientFun (I := CylModelI) G F0 p)
              (gradientFun (I := CylModelI) G F0 p) +
            metricScalarAt (I := CylModelI) G p) + F0 p -
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ))
        (perelmanWeightedMeasure (riemannianVolumeMeasure CylModelI Sec07CylModel G)
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) 1 F0) ∧
      Integrable (fun _ : Sec07CylModel => (1 : ℝ))
        (perelmanWeightedMeasure (riemannianVolumeMeasure CylModelI Sec07CylModel G)
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) 1 F0) ∧
      |1 - modelW G F0 / 2 - modelMass G F0 - (32 / 3 : ℝ) * a ^ 3| ≤
        C * (1 + R) ^ C * (a ^ 4 + a ^ 2 * modelN G F0 0 a hF0 + modelN G F0 0 a hF0 ^ 2)

/-- Faithful conditional proof of `LemCubicTaylorStatementFixed` from
`Sec08GeneralCoverCubicTaylorInput`: unconditionally lifts the `(c = 0)` cover expansion to all
`Gq : CylDeckGroup` and derives both displayed inequalities. -/
theorem lemCubicTaylorStatementFixed_of_coverTaylorInput
    (hin : Sec08GeneralCoverCubicTaylorInput) :
    LemCubicTaylorStatementFixed.{u} := by
  obtain ⟨δ0, C, hδ0, hC, hcov⟩ := hin
  refine ⟨δ0, C, hδ0, lt_of_lt_of_le (by norm_num) hC, ?_⟩
  intro Gq G F hF c R a hR hc hcomp hpot hsupp _hinvG _hinvF hsmall _hdecompG _hdecompF horth haR
  subst hc
  let F0 : Sec07CylModel → ℝ := fun p => F p - Gq.c
  have hF0 : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ F0 := hF.sub contMDiff_const
  have hpot0 : CompactSupportPotentialPerturbation F0 0 := by
    rcases hpot with ⟨K, hKc, hKs⟩
    refine ⟨K, hKc, fun p hp => ?_⟩
    dsimp only [F0]
    rw [hKs p hp, cylPotential_apply, cylPotential_apply]
    ring
  have hsupp0 : ∃ Kset : Set Sec07CylModel, IsCompact Kset ∧
      (∀ p : Sec07CylModel, p ∉ Kset → modelMetricPerturbation G p = 0) ∧
      (∀ p : Sec07CylModel, p ∉ Kset → modelPotentialError F0 0 p = 0) ∧
      Kset ⊆ {p : Sec07CylModel | |p.2| ≤ R} := by
    rcases hsupp with ⟨Kset, hKc, hG0, hF0s, hKR⟩
    refine ⟨Kset, hKc, hG0, fun p hp => ?_, hKR⟩
    have h := hF0s p hp
    unfold modelPotentialError cylPotential at h ⊢
    dsimp only [F0]; linarith
  have hsmall0 : ∀ p : Sec07CylModel, |p.2| ≤ R →
      tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 2
        (fun p => modelMetricPerturbation G p) 2 p ≤ δ0 ∧
      scalarJetNormAt (I := CylModelI) (N := Sec07CylModel) cylMetric
        (modelPotentialError F0 0) (modelPotentialError_contMDiff F0 0 hF0) 2 p ≤ δ0 := by
    intro p hp
    have heq : modelPotentialError F0 0 = modelPotentialError F Gq.c := by
      funext q; unfold modelPotentialError cylPotential; dsimp only [F0]; ring
    have hs := hsmall p hp
    refine ⟨hs.1, ?_⟩
    convert hs.2 using 2
  have hdecompF0 : ∀ p : Sec07CylModel,
      modelPotentialError F0 0 p = a * modelH p + modelQ F0 0 a p := fun p => by
    unfold modelQ; ring
  have hN_eq : modelN G F0 0 a hF0 = modelN G F Gq.c a hF := by
    unfold modelN modelH2Scalar modelQ
    have heq : (fun p => modelPotentialError F0 0 p - a * modelH p) =
        fun p => modelPotentialError F Gq.c p - a * modelH p := by
      funext p; unfold modelPotentialError cylPotential; dsimp only [F0]; ring
    congr 1; simp_rw [heq]
  obtain ⟨hInt, hOneInt, hcov_bd⟩ := hcov G F0 hF0 R a hR hcomp hpot0 hsupp0 hsmall0
    (fun p => by unfold modelZeta; simp only [add_sub_cancel]) hdecompF0 horth haR
  have hJeq := sec08_modelJQuot_eq_cover Gq G F hF hInt hOneInt
  rw [hN_eq] at hcov_bd
  have hfirst : |Gq.theta - modelWQuot Gq G F +
      (Gq.theta - 1) * (modelMassQuot Gq G F - 1) - (32 / 3 : ℝ) * a ^ 3| ≤
      C * (1 + R) ^ C * (a ^ 4 + a ^ 2 * modelN G F Gq.c a hF +
        modelN G F Gq.c a hF ^ 2) := by
    rw [hJeq]
    exact hcov_bd
  exact ⟨hfirst, fun W => sec08_cubicTaylorFixed_second_of_first Gq hfirst hC W⟩

/-- Conditional form of the packet headline: the repaired manuscript statement
`LemCubicTaylorStatement` follows from the general cover cubic-Taylor input. -/
theorem lem_cubic_taylor_of_coverTaylorInput
    (hin : Sec08GeneralCoverCubicTaylorInput) :
    LemCubicTaylorStatement.{u} :=
  lemCubicTaylorStatementFixed_of_coverTaylorInput hin

/-- Unconditional improper-integral bound for `prop:integrated-slow-defect`
(`paper/generic-type-i.tex:4548-4590`): given `-D' = 2 I ≥ 0`, `D → 0`,
`|D(v) - 1/(6 v³)| ≤ Cε v^{-4+ε}`, and `0 ≤ F(v) ≤ I(v) - 1/(4 v⁴) + C₁ v^{-5+ε}`, proves
`∫_s^∞ F(v) dv ≤ (Cε/2 + C₁/(4-ε)) s^{-4+ε}`. -/
theorem sec08_integrated_slow_defect_ode {s0 ε Cε C₁ : ℝ} (hs0 : 1 ≤ s0)
    (hε0 : 0 < ε) (hε1 : ε < 1) (_hCε : 0 ≤ Cε) (_hC1 : 0 ≤ C₁) {D I F : ℝ → ℝ}
    (hD_deriv : ∀ v : ℝ, s0 ≤ v → HasDerivAt D (-2 * I v) v)
    (hI_nn : ∀ v : ℝ, s0 ≤ v → 0 ≤ I v)
    (hD_tend : Tendsto D atTop (𝓝 0))
    (hD_slow : ∀ v : ℝ, s0 ≤ v → |D v - 1 / (6 * v ^ 3)| ≤ Cε * Real.rpow v (-4 + ε))
    (hF_meas : ∀ s : ℝ, s0 ≤ s → AEStronglyMeasurable F (volume.restrict (Set.Ioi s)))
    (hF_nn : ∀ v : ℝ, s0 ≤ v → 0 ≤ F v)
    (hF_bd : ∀ v : ℝ, s0 ≤ v → F v ≤ I v - 1 / (4 * v ^ 4) + C₁ * Real.rpow v (-5 + ε)) :
    ∀ s : ℝ, s0 ≤ s →
      IntegrableOn F (Set.Ioi s) volume ∧
      (∫ v : ℝ in Set.Ioi s, F v ∂volume) ≤ (Cε / 2 + C₁ / (4 - ε)) * Real.rpow s (-4 + ε) := by
  intro s hs
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_trans hs0 hs)
  have hderiv_neg : IntegrableOn (fun v : ℝ => -2 * I v) (Set.Ioi s) volume :=
    integrableOn_Ioi_deriv_of_nonpos' (fun v hv => hD_deriv v (le_trans hs hv))
      (fun v hv => by linarith [hI_nn v (le_trans hs hv.out.le)]) hD_tend
  have hI_int : IntegrableOn I (Set.Ioi s) volume := by
    have hfun : I = fun v : ℝ => (-(1 / 2 : ℝ)) * (-2 * I v) := by funext v; ring
    rw [hfun]
    exact hderiv_neg.const_mul (-(1 / 2 : ℝ))
  have hI_integral : (∫ v : ℝ in Set.Ioi s, I v ∂volume) = D s / 2 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonpos' (fun v hv => hD_deriv v (le_trans hs hv))
      (fun v hv => by linarith [hI_nn v (le_trans hs hv.out.le)]) hD_tend
    have hfun : (fun v : ℝ => I v) = fun v : ℝ => (-(1 / 2 : ℝ)) * (-2 * I v) := by
      funext v; ring
    rw [hfun, MeasureTheory.integral_const_mul, h]
    ring
  have hv4_int : IntegrableOn (fun v : ℝ => (1 / 4 : ℝ) * Real.rpow v (-4))
      (Set.Ioi s) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hs_pos).const_mul (1 / 4 : ℝ)
  have hv4_integral : (∫ v : ℝ in Set.Ioi s, (1 / 4 : ℝ) * Real.rpow v (-4) ∂volume) =
      1 / (12 * s ^ 3) := by
    rw [MeasureTheory.integral_const_mul]
    change (1 / 4 : ℝ) * (∫ t : ℝ in Set.Ioi s, t ^ (-4 : ℝ)) = 1 / (12 * s ^ 3)
    rw [integral_Ioi_rpow_of_lt (by norm_num) hs_pos, show (-4 + 1 : ℝ) = -3 by norm_num,
      Real.rpow_neg hs_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hs_pos.ne']
    ring
  have herr_int : IntegrableOn (fun v : ℝ => C₁ * Real.rpow v (-5 + ε)) (Set.Ioi s) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : (-5 + ε : ℝ) < -1) hs_pos).const_mul C₁
  have herr_integral : (∫ v : ℝ in Set.Ioi s, C₁ * Real.rpow v (-5 + ε) ∂volume) =
      (C₁ / (4 - ε)) * Real.rpow s (-4 + ε) := by
    rw [MeasureTheory.integral_const_mul]
    change C₁ * (∫ t : ℝ in Set.Ioi s, t ^ (-5 + ε)) = (C₁ / (4 - ε)) * s ^ (-4 + ε)
    rw [integral_Ioi_rpow_of_lt (by linarith : (-5 + ε : ℝ) < -1) hs_pos,
      show (-5 + ε + 1 : ℝ) = -4 + ε by ring]
    field_simp [show (-4 + ε : ℝ) ≠ 0 by linarith, show (4 - ε : ℝ) ≠ 0 by linarith]
    ring
  let G : ℝ → ℝ := fun v => I v - (1 / 4 : ℝ) * Real.rpow v (-4) + C₁ * Real.rpow v (-5 + ε)
  have hG1 : IntegrableOn (fun v : ℝ => I v - (1 / 4 : ℝ) * Real.rpow v (-4))
      (Set.Ioi s) volume := hI_int.sub hv4_int
  have hG_int : IntegrableOn G (Set.Ioi s) volume := hG1.add herr_int
  have hF_dom : ∀ᵐ v ∂(volume.restrict (Set.Ioi s)), ‖F v‖ ≤ G v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_ge : s0 ≤ v := le_trans hs hv.out.le
    have hv_pos : 0 < v := lt_trans hs_pos hv.out
    have h14 : 1 / (4 * v ^ 4) = (1 / 4 : ℝ) * Real.rpow v (-4) := by
      change _ = (1 / 4 : ℝ) * v ^ (-(4 : ℝ))
      rw [Real.rpow_neg hv_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hv_pos.ne']
    have hbd := hF_bd v hv_ge
    rw [h14] at hbd
    rw [Real.norm_of_nonneg (hF_nn v hv_ge)]
    exact hbd
  have hF_int : IntegrableOn F (Set.Ioi s) volume := Integrable.mono' hG_int (hF_meas s hs) hF_dom
  refine ⟨hF_int, ?_⟩
  have hmono : (∫ v : ℝ in Set.Ioi s, F v ∂volume) ≤ ∫ v : ℝ in Set.Ioi s, G v ∂volume := by
    refine integral_mono_ae hF_int hG_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := lt_trans hs_pos hv.out
    have h14 : 1 / (4 * v ^ 4) = (1 / 4 : ℝ) * Real.rpow v (-4) := by
      change _ = (1 / 4 : ℝ) * v ^ (-(4 : ℝ))
      rw [Real.rpow_neg hv_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hv_pos.ne']
    have hbd := hF_bd v (le_trans hs hv.out.le)
    rwa [h14] at hbd
  have hG_integral : (∫ v : ℝ in Set.Ioi s, G v ∂volume) =
      (D s - 1 / (6 * s ^ 3)) / 2 + (C₁ / (4 - ε)) * Real.rpow s (-4 + ε) := by
    have hsub : (∫ v : ℝ in Set.Ioi s, I v - (1 / 4 : ℝ) * Real.rpow v (-4) ∂volume) =
        D s / 2 - 1 / (12 * s ^ 3) := by
      rw [integral_sub hI_int hv4_int, hI_integral, hv4_integral]
    dsimp only [G]
    rw [integral_add hG1 herr_int, hsub, herr_integral]
    ring
  have hD_err := (abs_le.mp (hD_slow s hs)).2
  rw [hG_integral] at hmono
  linarith


/-- Faithful non-circular proof of `PropSharpInstantGradientStatement` from
`Sec08SharpGradientSlicePDEInput`: derives `D ≤ (√2/3) I^{3/4} + C I^{1 - ε}` unconditionally
via `sec08_instant_gradient_of_projection_bound` and then drives `sec08_sharp_instant_gradient_ode`
at `δ = ε/4` to obtain `D(s) ≤ 1/(6 s³) + C s^{-4+ε}` and
`∫_s^∞ √(I(v)) dv ≤ 1/(2 s) + C s^{-2+ε}`. -/
theorem propSharpInstantGradient_of_sec07Inputs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    {S : DifferentialGeometry.RicciFlow.SolutionOn (I := I) (M := M)
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    (hPDE : ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}),
      IsClosedRicciFlowHeatKernel (S := S) (K := K) →
      HasSmoothDensity (S := S) (K := K) z →
      HasCylindricalTangentAtAllScales (S := S) (K := K) G z →
      Sec08SharpGradientSlicePDEInput S K z G) :
    PropSharpInstantGradientStatement (I := I) (M := M) (T := T) (hT := hT)
      (S := S) (K := K) := by
  intro z G hclosed hsmooth htan ε hε0 hε4
  have hs := hPDE z G hclosed hsmooth htan
  obtain ⟨s_i1, hs_i1⟩ := eventually_atTop.1
    (hs.tendsto_defect (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨a_e, Cp_e, s0_e, hCp_e, hpe⟩ := hs.proj_and_cubic ε hε0 hε4
  obtain ⟨a_q, Cp_q, s0_q, hCp_q, hpq⟩ :=
    hs.proj_and_cubic (ε / 4) (by linarith) (by linarith)
  let C_inst : ℝ := Cp_e + 16 * Real.sqrt (1 / 8 + Cp_e / 32) * (Cp_e / 32)
  let C_grad : ℝ := Cp_q + 16 * Real.sqrt (1 / 8 + Cp_q / 32) * (Cp_q / 32)
  have hC_inst_nn : 0 ≤ C_inst := by dsimp only [C_inst]; positivity
  have hC_grad_nn : 0 ≤ C_grad := by dsimp only [C_grad]; positivity
  obtain ⟨s0_d, hD_deriv⟩ := hs.deriv_D
  let s0_ode : ℝ := max (max s0_d (max s0_q s_i1)) 1
  obtain ⟨C_ode, s1_ode, hC_ode, hs1_ge, h_ode⟩ :=
    sec08_sharp_instant_gradient_ode (s0 := s0_ode) (C0 := C_grad) (δ := ε / 4)
      (le_max_right _ _) hC_grad_nn (by linarith : 0 < ε / 4) (by linarith : ε / 4 < 1 / 4)
      (fun v hv => hD_deriv v (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hv))
      (fun v _ => hs.nonneg_defect v) hs.tendsto_D
      (fun v hv => by
        have hv_q : s0_q ≤ v := le_trans (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _))) hv
        have hv_1 : s_i1 ≤ v := le_trans (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _))) hv
        exact sec08_instant_gradient_of_projection_bound (by linarith) (by linarith) hCp_q
          (hs.nonneg_defect v) (hs_i1 v hv_1) (hpq v hv_q).1 (hpq v hv_q).2)
  refine ⟨max C_inst C_ode, max (max s0_e s_i1) s1_ode,
    le_trans hC_inst_nn (le_max_left _ _), fun s hs_le => ?_⟩
  have hs_e : s0_e ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs_le
  have hs_1 : s_i1 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs_le
  have h_inst := sec08_instant_gradient_of_projection_bound hε0 hε4 hCp_e
    (hs.nonneg_defect s) (hs_i1 s hs_1) (hpe s hs_e).1 (hpe s hs_e).2
  have h23 := h_ode s (le_trans (le_max_right _ _) hs_le)
  rw [show 4 * (ε / 4) = ε by ring] at h23
  have hI_nn := hs.nonneg_defect s
  have hC1 : C_inst ≤ max C_inst C_ode := le_max_left _ _
  have hC2 : C_ode ≤ max C_inst C_ode := le_max_right _ _
  have hs_nn : 0 ≤ s := le_trans zero_le_one (le_trans (le_trans (le_max_right _ _) hs1_ge)
    (le_trans (le_max_right _ _) hs_le))
  refine ⟨le_trans h_inst
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hI_nn _))),
    le_trans h23.1 (add_le_add le_rfl (mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hs_nn _))),
    le_trans h23.2.2 (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hs_nn (-2 + ε))))⟩


/-- Upstream localized-moment variation input for `prop:integrated-slow-defect`.
Contains ONLY slice ODE and localized-variation identities (`8 u' = P + e_cut`, `S_norm ≤ 16 + ...`,
`|e_cut| ≤ C_e (...)`) without assuming the slow defect integral bound or slow branch rates. -/
structure Sec08SlowLocalizedVariationInput
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    (S : DifferentialGeometry.RicciFlow.SolutionOn (I := I) (M := M)
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ)
    (z : TerminalKernel S K) (G : CylDeckGroup.{u}) : Prop where
  (hk : IsClosedRicciFlowHeatKernel (S := S) (K := K))
  (hdens : HasSmoothDensity (S := S) (K := K) z)
  (htang : HasCylindricalTangentAtAllScales (S := S) (K := K) G z)
  (variation_bound : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∃ (s0 C_J C_e : ℝ) (u' P S_norm e_cut : ℝ → ℝ),
      1 ≤ s0 ∧ 0 ≤ C_J ∧ 0 ≤ C_e ∧
      (∀ v : ℝ, s0 ≤ v → HasDerivAt (properD (S := S) (K := K) G z)
        (-2 * solitonDefect (S := S) (K := K) z v) v) ∧
      (∀ v : ℝ, s0 ≤ v → 0 ≤ solitonDefect (S := S) (K := K) z v) ∧
      Tendsto (properD (S := S) (K := K) G z) atTop (𝓝 0) ∧
      (∀ v : ℝ, s0 ≤ v →
        HasDerivAt (fun s => properUWith (S := S) (K := K) G z s 2 3) (u' v) v) ∧
      ContinuousOn u' (Set.Ici s0) ∧
      (∀ s : ℝ, s0 ≤ s →
        AEStronglyMeasurable (slowDefectIntegrand (S := S) (K := K) G z)
          (volume.restrict (Set.Ioi s))) ∧
      (∀ v : ℝ, s0 ≤ v → 0 ≤ slowDefectIntegrand (S := S) (K := K) G z v) ∧
      (∀ v : ℝ, s0 ≤ v →
        slowDefectIntegrand (S := S) (K := K) G z v ≤
          solitonDefect (S := S) (K := K) z v + (1 / (4 * v ^ 2)) * P v +
            (1 / (64 * v ^ 4)) * S_norm v) ∧
      (∀ v : ℝ, s0 ≤ v → 8 * u' v = P v + e_cut v) ∧
      (∀ v : ℝ, s0 ≤ v → S_norm v ≤ 16 + C_J * Real.rpow v (-1 + ε)) ∧
      (∀ v : ℝ, s0 ≤ v →
        |e_cut v| ≤ C_e * (Real.sqrt (solitonDefect (S := S) (K := K) z v) *
          Real.rpow v (-1 + ε) + Real.rpow v (-3 + ε))))

/-- Derivation of `PropIntegratedSlowDefectStatement` from `Sec08SlowLocalizedVariationInput`
and `ProperSlowBranch`: eliminates the circular `slice_defect_diff` assumption. -/
theorem propIntegratedSlowDefect_of_variationInput
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    {S : DifferentialGeometry.RicciFlow.SolutionOn (I := I) (M := M)
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    (hvar : ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}),
      IsClosedRicciFlowHeatKernel (S := S) (K := K) →
      HasSmoothDensity (S := S) (K := K) z →
      HasCylindricalTangentAtAllScales (S := S) (K := K) G z →
      Sec08SlowLocalizedVariationInput S K z G) :
    PropIntegratedSlowDefectStatement (I := I) (M := M) (T := T) (hT := hT)
      (S := S) (K := K) := by
  intro z G hk hdens htang hslow ε hε
  let ε' : ℝ := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_lt : ε' < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  obtain ⟨Cε, hCε, s1, hs1⟩ := hslow.1 ε' hε'_pos
  obtain ⟨s2, C_J, C_e, u', P, S_norm, e_cut, hs2, hCJ, hCe,
    hD_deriv, hI_nn, hD_tend, hu_deriv, hu'_cont, hF_meas, hF_nn, hF_exp,
    hvar_eq, hS_norm, he_cut⟩ :=
    (hvar z G hk hdens htang).variation_bound ε' hε'_pos hε'_lt
  let s0 : ℝ := max s1 s2
  have hs0 : 1 ≤ s0 := le_trans hs2 (le_max_right _ _)
  obtain ⟨C_out, hC_out_nn, hbound⟩ := sec08_integrated_slow_defect_of_variation
    hs0 hε'_pos hε'_lt hCε hCJ hCe
    (fun v hv => hD_deriv v (le_trans (le_max_right _ _) hv))
    (fun v hv => hI_nn v (le_trans (le_max_right _ _) hv))
    hD_tend
    (fun v hv => hu_deriv v (le_trans (le_max_right _ _) hv))
    (hu'_cont.mono (fun _ hv => le_trans (le_max_right _ _) hv))
    (fun v hv => (hs1 v (le_trans (le_max_left _ _) hv)).1)
    (fun v hv => (hs1 v (le_trans (le_max_left _ _) hv)).2.1)
    (fun s hs => hF_meas s (le_trans (le_max_right _ _) hs))
    (fun v hv => hF_nn v (le_trans (le_max_right _ _) hv))
    (fun v hv => hF_exp v (le_trans (le_max_right _ _) hv))
    (fun v hv => hvar_eq v (le_trans (le_max_right _ _) hv))
    (fun v hv => hS_norm v (le_trans (le_max_right _ _) hv))
    (fun v hv => he_cut v (le_trans (le_max_right _ _) hv))
  refine ⟨C_out, s0, hC_out_nn, fun s hs => ?_⟩
  have hs1_le : 1 ≤ s := le_trans hs0 hs
  have hrp : Real.rpow s (-4 + ε') ≤ Real.rpow s (-4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hs1_le (by linarith)
  exact le_trans (hbound s hs).2 (mul_le_mul_of_nonneg_left hrp hC_out_nn)

/-! ## Non-circular `ThmProperDichotomyStatement` derivation -/

/-- Fiberwise Cauchy–Schwarz inequality for `(0, k)` tensors with respect to any smooth metric. -/
theorem sec08_inner0S_sq_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (y : M) (k : ℕ)
    (A B : Tensor0SBundle.Tensor0SSpace k I y) :
    Tensor0SBundle.inner0S (I := I) (M := M) g y k A B ^ 2 ≤
      Tensor0SBundle.normSq0S (I := I) (M := M) g y k A *
        Tensor0SBundle.normSq0S (I := I) (M := M) g y k B := by
  let a : ℝ := Tensor0SBundle.normSq0S (I := I) (M := M) g y k B
  let b : ℝ := Tensor0SBundle.inner0S (I := I) (M := M) g y k A B
  let c : ℝ := Tensor0SBundle.normSq0S (I := I) (M := M) g y k A
  have ha_nn : 0 ≤ a := Tensor0SBundle.normSq0S_nonneg (I := I) (M := M) g y k B
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * b + c := by
    intro t
    have hnn := Tensor0SBundle.normSq0S_nonneg (I := I) (M := M) g y k (A + t • B)
    rw [Tensor0SBundle.normSq0S_add, Tensor0SBundle.inner0S_smul_right,
      Tensor0SBundle.normSq0S_smul] at hnn
    dsimp only [a, b, c]
    linarith
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · have hb0 : b = 0 := by
      by_contra hne
      have hq := hquad (-(c + 1) / (2 * b))
      rw [← ha0] at hq
      have hne2 : 2 * b ≠ 0 := mul_ne_zero (by norm_num) hne
      have heq : (-(c + 1) / (2 * b)) ^ 2 * 0 + 2 * (-(c + 1) / (2 * b)) * b + c = -1 := by
        field_simp [hne2]; ring
      linarith
    change b ^ 2 ≤ c * a
    rw [hb0, ← ha0]
    norm_num
  · have hq := hquad (-b / a)
    have heq : (-b / a) ^ 2 * a + 2 * (-b / a) * b + c = c - b ^ 2 / a := by
      field_simp [ha_pos.ne']; ring
    rw [heq] at hq
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hq) ha_pos.le
    rw [mul_div_cancel₀ _ ha_pos.ne'] at hmul
    change b ^ 2 ≤ c * a
    exact hmul.trans_eq (mul_comm a c)

/-- Measure-level Cauchy–Schwarz inequality: if `0 ≤ φ`, `0 ≤ ψ`, and `ι² ≤ φ * ψ` pointwise,
then `(∫ ι dμ)² ≤ (∫ φ dμ) * (∫ ψ dμ)`. -/
theorem sec08_l2_inner_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {φ ψ ι : α → ℝ} (hφ_int : Integrable φ μ) (hψ_int : Integrable ψ μ) (hι_int : Integrable ι μ)
    (hφ : ∀ y : α, 0 ≤ φ y) (hψ : ∀ y : α, 0 ≤ ψ y) (hcs : ∀ y : α, ι y ^ 2 ≤ φ y * ψ y) :
    (∫ y : α, ι y ∂μ) ^ 2 ≤ (∫ y : α, φ y ∂μ) * (∫ y : α, ψ y ∂μ) := by
  let A : ℝ := ∫ y : α, ψ y ∂μ
  let B : ℝ := ∫ y : α, ι y ∂μ
  let C : ℝ := ∫ y : α, φ y ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg hψ
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    intro t
    have hpt : ∀ y : α, 0 ≤ t ^ 2 * ψ y + 2 * t * ι y + φ y := by
      intro y
      rcases eq_or_lt_of_le (hψ y) with h0 | hpos
      · have hι0 : ι y ^ 2 ≤ 0 := by simpa [← h0] using hcs y
        have hi : ι y = 0 := sq_nonneg (ι y) |>.antisymm hι0 |> fun h => sq_eq_zero_iff.mp h.symm
        rw [← h0, hi]; linarith [hφ y]
      · have hsq : 0 ≤ (t * ψ y + ι y) ^ 2 + (φ y * ψ y - ι y ^ 2) :=
          add_nonneg (sq_nonneg _) (sub_nonneg.mpr (hcs y))
        have hfac : ψ y * (t ^ 2 * ψ y + 2 * t * ι y + φ y) =
            (t * ψ y + ι y) ^ 2 + (φ y * ψ y - ι y ^ 2) := by ring
        nlinarith
    have hint1 : Integrable (fun y => t ^ 2 * ψ y + 2 * t * ι y) μ :=
      (hψ_int.const_mul (t ^ 2)).add (hι_int.const_mul (2 * t))
    have hlin : (∫ y : α, t ^ 2 * ψ y + 2 * t * ι y + φ y ∂μ) = t ^ 2 * A + 2 * t * B + C := by
      have ha1 := MeasureTheory.integral_add hint1 hφ_int
      have ha2 := MeasureTheory.integral_add (hψ_int.const_mul (t ^ 2)) (hι_int.const_mul (2 * t))
      rw [ha1, ha2, integral_const_mul, integral_const_mul]
    rw [← hlin]
    exact integral_nonneg hpt
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hne
      have hq := hquad (-(C + 1) / (2 * B))
      rw [← hA0] at hq
      have hne2 : 2 * B ≠ 0 := mul_ne_zero (by norm_num) hne
      have heq : (-(C + 1) / (2 * B)) ^ 2 * 0 + 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
        field_simp [hne2]; ring
      linarith
    change B ^ 2 ≤ C * A
    rw [hB0, ← hA0]
    norm_num
  · have hq := hquad (-B / A)
    have heq : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [heq] at hq
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hq) hA_pos.le
    rw [mul_div_cancel₀ _ hA_pos.ne'] at hmul
    change B ^ 2 ≤ C * A
    exact hmul.trans_eq (mul_comm A C)

/-- Derivation of the slow-branch lower defect bound `I(v) ≥ cI v^{-4}` from
`Sec08MomentRiccatiInputWith u γ`, `s * u s → 1/4`, localized variation `8 u' = P + e_cut`,
`P² ≤ S_max * I`, and cutoff bound `|e_cut| ≤ C_e (√I v^{-1+ε} + v^{-3+ε})`. -/
theorem sec08_slow_defect_lower_of_variation {u I P e_cut : ℝ → ℝ} {γ ε S_max C_e : ℝ}
    (hu : Sec08MomentRiccatiInputWith u γ)
    (htend : Tendsto (fun s : ℝ => s * u s) atTop (𝓝 (1 / 4)))
    (hS : 0 < S_max) (_hCe : 0 ≤ C_e) (hε0 : 0 < ε) (hε2 : ε < 1 / 2)
    (hvar : ∀ᶠ v : ℝ in atTop,
      0 ≤ I v ∧ 8 * deriv u v = P v + e_cut v ∧ |P v| ≤ Real.sqrt (S_max * I v) ∧
      |e_cut v| ≤ C_e * (Real.sqrt (I v) * Real.rpow v (-1 + ε) + Real.rpow v (-3 + ε))) :
    ∃ cI : ℝ, 0 < cI ∧ ∀ᶠ v : ℝ in atTop, cI * Real.rpow v (-4) ≤ I v := by
  obtain ⟨s0, C0, hs0, hγ, hC0, hric⟩ := hu
  let δ : ℝ := min (γ / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδγ : δ ≤ γ := le_trans (min_le_left _ _) (by linarith)
  obtain ⟨C1, hC1, hu_rate⟩ := sec08_riccati_slow_rate
    ⟨s0, C0, hs0, hγ, hC0, hric⟩ htend hδ0 hδ1 hδγ
  obtain ⟨s_u, hs_u⟩ := eventually_atTop.1 hu_rate
  obtain ⟨s_v, hs_v⟩ := eventually_atTop.1 hvar
  let C_err : ℝ := 8 * C0 + 32 * C1 * (C1 + 1)
  have hCerr_nn : 0 ≤ C_err := by dsimp only [C_err]; positivity
  have htd1 : Tendsto (fun x : ℝ => C_err * Real.rpow x (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ0).const_mul C_err
  obtain ⟨s_d1, hs_d1⟩ := eventually_atTop.1
    (htd1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  have hte1 : Tendsto (fun x : ℝ => C_e * Real.rpow x (-(1 - ε))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - ε)).const_mul C_e
  obtain ⟨s_e1, hs_e1⟩ := eventually_atTop.1
    (hte1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  let s_start : ℝ := max (max (max s0 1) (max s_u s_v)) (max s_d1 s_e1)
  let cI : ℝ := 1 / (Real.sqrt S_max + 1) ^ 2
  refine ⟨cI, by positivity, eventually_atTop.2 ⟨s_start, fun v hv => ?_⟩⟩
  have hv_s0 : s0 ≤ v := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hv
  have hv_1 : 1 ≤ v := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hv
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv_1
  have hv_u : s_u ≤ v := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hv
  have hv_v : s_v ≤ v := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hv
  have hv_d1 : s_d1 ≤ v := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hv
  have hv_e1 : s_e1 ≤ v := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hv
  obtain ⟨hI_nn, h8u, hP_bd, he_bd⟩ := hs_v v hv_v
  have hdu_bd := (hric v hv_s0).2
  have hu_bd := hs_u v hv_u
  have hv_1δ : Real.rpow v (-(1 + δ)) ≤ Real.rpow v (-1) :=
    Real.rpow_le_rpow_of_exponent_le hv_1 (by linarith)
  have hv_m1 : Real.rpow v (-1) = v⁻¹ := Real.rpow_neg_one v
  have hv_sum : |u v + 1 / (4 * v)| ≤ (C1 + 1) * v⁻¹ := by
    have htri : |u v + 1 / (4 * v)| ≤ |u v - 1 / (4 * v)| + |1 / (2 * v)| := by
      have : u v + 1 / (4 * v) = (u v - 1 / (4 * v)) + 1 / (2 * v) := by ring
      rw [this]; exact abs_add_le _ _
    have h1 : |u v - 1 / (4 * v)| ≤ C1 * v⁻¹ :=
      le_trans hu_bd (by rw [← hv_m1]; exact mul_le_mul_of_nonneg_left hv_1δ hC1)
    have h2 : |1 / (2 * v)| ≤ v⁻¹ := by
      rw [abs_of_pos (by positivity : 0 < 1 / (2 * v)),
        show (1 / (2 * v) : ℝ) = (1 / 2) * v⁻¹ by ring]
      nlinarith [inv_pos.mpr hv_pos]
    nlinarith
  have husq_bd : |u v ^ 2 - 1 / (16 * v ^ 2)| ≤ C1 * (C1 + 1) * Real.rpow v (-(2 + δ)) := by
    have hfac : u v ^ 2 - 1 / (16 * v ^ 2) = (u v - 1 / (4 * v)) * (u v + 1 / (4 * v)) := by ring
    rw [hfac, abs_mul]
    have hm := mul_le_mul hu_bd hv_sum (abs_nonneg _)
      (mul_nonneg hC1 (Real.rpow_nonneg hv_pos.le _))
    have hpow : Real.rpow v (-(1 + δ)) * v⁻¹ = Real.rpow v (-(2 + δ)) := by
      rw [← hv_m1, sec08_rpow_add_of_pos hv_pos]; congr 1; ring
    refine hm.trans_eq ?_
    calc (C1 * Real.rpow v (-(1 + δ))) * ((C1 + 1) * v⁻¹)
        = C1 * (C1 + 1) * (Real.rpow v (-(1 + δ)) * v⁻¹) := by ring
      _ = C1 * (C1 + 1) * Real.rpow v (-(2 + δ)) := by rw [hpow]
  have hv_γδ : Real.rpow v (-(2 + γ)) ≤ Real.rpow v (-(2 + δ)) :=
    Real.rpow_le_rpow_of_exponent_le hv_1 (by linarith)
  have h8_err : |8 * deriv u v + 2 / v ^ 2| ≤ C_err * Real.rpow v (-(2 + δ)) := by
    have hid : 8 * deriv u v + 2 / v ^ 2 =
        8 * (deriv u v + 4 * u v ^ 2) - 32 * (u v ^ 2 - 1 / (16 * v ^ 2)) := by ring
    rw [hid]
    have htri : |8 * (deriv u v + 4 * u v ^ 2) - 32 * (u v ^ 2 - 1 / (16 * v ^ 2))| ≤
        8 * |deriv u v + 4 * u v ^ 2| + 32 * |u v ^ 2 - 1 / (16 * v ^ 2)| := by
      calc |8 * (deriv u v + 4 * u v ^ 2) - 32 * (u v ^ 2 - 1 / (16 * v ^ 2))|
          ≤ |8 * (deriv u v + 4 * u v ^ 2)| + |-(32 * (u v ^ 2 - 1 / (16 * v ^ 2)))| :=
              by rw [sub_eq_add_neg]; exact abs_add_le _ _
        _ = 8 * |deriv u v + 4 * u v ^ 2| + 32 * |u v ^ 2 - 1 / (16 * v ^ 2)| := by
              rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
                abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    have h1 := mul_le_mul_of_nonneg_left (le_trans hdu_bd (mul_le_mul_of_nonneg_left hv_γδ hC0))
      (by norm_num : (0 : ℝ) ≤ 8)
    have h2 := mul_le_mul_of_nonneg_left husq_bd (by norm_num : (0 : ℝ) ≤ 32)
    dsimp only [C_err]
    linarith
  have hv_d_sm : C_err * Real.rpow v (-(2 + δ)) ≤ 1 / (2 * v ^ 2) := by
    have hsp : Real.rpow v (-(2 + δ)) = (v ^ 2)⁻¹ * Real.rpow v (-δ) := by
      rw [← sec08_rpow_neg2 hv_pos, sec08_rpow_add_of_pos hv_pos]; congr 1; ring
    have hd1 : C_err * Real.rpow v (-δ) ≤ 1 / 2 := hs_d1 v hv_d1
    rw [hsp]
    calc C_err * ((v ^ 2)⁻¹ * Real.rpow v (-δ))
        = (v ^ 2)⁻¹ * (C_err * Real.rpow v (-δ)) := by ring
      _ ≤ (v ^ 2)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ = 1 / (2 * v ^ 2) := by ring
  have h8_lo : 3 / (2 * v ^ 2) ≤ |8 * deriv u v| := by
    have htri : 2 / v ^ 2 ≤ |8 * deriv u v| + |8 * deriv u v + 2 / v ^ 2| := by
      have hid : 2 / v ^ 2 = 8 * deriv u v + 2 / v ^ 2 + (-(8 * deriv u v)) := by ring
      calc 2 / v ^ 2 ≤ |2 / v ^ 2| := le_abs_self _
        _ = |(8 * deriv u v + 2 / v ^ 2) + -(8 * deriv u v)| := by rw [← hid]
        _ ≤ |8 * deriv u v + 2 / v ^ 2| + |-(8 * deriv u v)| := abs_add_le _ _
        _ = |8 * deriv u v| + |8 * deriv u v + 2 / v ^ 2| := by rw [abs_neg]; ring
    linarith [le_trans h8_err hv_d_sm, show 2 / v ^ 2 - 1 / (2 * v ^ 2) = 3 / (2 * v ^ 2) by ring]
  have he1_bd : C_e * Real.rpow v (-1 + ε) ≤ 1 / 2 := by
    have h1 := hs_e1 v hv_e1
    convert h1 using 2; ring_nf
  have he3_bd : C_e * Real.rpow v (-3 + ε) ≤ 1 / (2 * v ^ 2) := by
    have hsp : Real.rpow v (-3 + ε) = (v ^ 2)⁻¹ * Real.rpow v (-1 + ε) := by
      rw [← sec08_rpow_neg2 hv_pos, sec08_rpow_add_of_pos hv_pos]; congr 1; ring
    rw [hsp]
    calc C_e * ((v ^ 2)⁻¹ * Real.rpow v (-1 + ε))
        = (v ^ 2)⁻¹ * (C_e * Real.rpow v (-1 + ε)) := by ring
      _ ≤ (v ^ 2)⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left he1_bd (by positivity)
      _ = 1 / (2 * v ^ 2) := by ring
  have h8_up : |8 * deriv u v| ≤
      (Real.sqrt S_max + 1) * Real.sqrt (I v) + 1 / (2 * v ^ 2) := by
    have htri : |8 * deriv u v| ≤ |P v| + |e_cut v| := by
      rw [h8u]; exact abs_add_le _ _
    have hP' : |P v| ≤ Real.sqrt S_max * Real.sqrt (I v) := by
      rw [← Real.sqrt_mul hS.le]; exact hP_bd
    have he' : |e_cut v| ≤ Real.sqrt (I v) + 1 / (2 * v ^ 2) := by
      have h1 : C_e * (Real.sqrt (I v) * Real.rpow v (-1 + ε)) ≤ (1 / 2) * Real.sqrt (I v) := by
        calc C_e * (Real.sqrt (I v) * Real.rpow v (-1 + ε))
            = (C_e * Real.rpow v (-1 + ε)) * Real.sqrt (I v) := by ring
          _ ≤ (1 / 2) * Real.sqrt (I v) :=
              mul_le_mul_of_nonneg_right he1_bd (Real.sqrt_nonneg _)
      have h2 : C_e * (Real.sqrt (I v) * Real.rpow v (-1 + ε) + Real.rpow v (-3 + ε)) ≤
          (1 / 2) * Real.sqrt (I v) + 1 / (2 * v ^ 2) := by
        calc C_e * (Real.sqrt (I v) * Real.rpow v (-1 + ε) + Real.rpow v (-3 + ε))
            = C_e * (Real.sqrt (I v) * Real.rpow v (-1 + ε)) + C_e * Real.rpow v (-3 + ε) := by
                ring
          _ ≤ (1 / 2) * Real.sqrt (I v) + 1 / (2 * v ^ 2) := add_le_add h1 he3_bd
      have hsr : 0 ≤ Real.sqrt (I v) := Real.sqrt_nonneg _
      linarith [he_bd]
    linarith
  have h8_lo' : 3 / 2 * (1 / v ^ 2) ≤ |8 * deriv u v| :=
    h8_lo.trans_eq' (by ring)
  have h8_up' : |8 * deriv u v| ≤
      (Real.sqrt S_max + 1) * Real.sqrt (I v) + 1 / 2 * (1 / v ^ 2) :=
    h8_up.trans_eq (by ring)
  have hsq_lo : 1 / v ^ 2 ≤ (Real.sqrt S_max + 1) * Real.sqrt (I v) := by linarith [h8_lo', h8_up']
  have hsq2 : 1 / v ^ 4 ≤ (Real.sqrt S_max + 1) ^ 2 * I v := by
    have hp := pow_le_pow_left₀ (by positivity) hsq_lo 2
    rw [mul_pow, Real.sq_sqrt hI_nn, div_pow, one_pow, show (v ^ 2) ^ 2 = v ^ 4 by ring] at hp
    exact hp
  have hpos_den : 0 < (Real.sqrt S_max + 1) ^ 2 := by positivity
  rw [sec08_rpow_neg4 hv_pos]
  dsimp only [cI]
  calc 1 / (Real.sqrt S_max + 1) ^ 2 * (v ^ 4)⁻¹
      = (1 / v ^ 4) / (Real.sqrt S_max + 1) ^ 2 := by ring
    _ ≤ ((Real.sqrt S_max + 1) ^ 2 * I v) / (Real.sqrt S_max + 1) ^ 2 :=
        div_le_div_of_nonneg_right hsq2 hpos_den.le
    _ = I v := by field_simp [hpos_den.ne']

/-- Antitonicity of `chartRadius` in the jet regularity order `j`: any admissible `C^{j₂}` chart
is also an admissible `C^{j₁}` chart for `j₁ ≤ j₂`, since `chartError` is a monotone sum of
nonnegative covariant jet norms. -/
theorem sec08_chartRadius_mono
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    (G : CylDeckGroup.{u}) (z : TerminalKernel S K) (lam : ℝ) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂)
    (hBdd : BddAbove {s : ℝ | 0 ≤ s ∧
      Nonempty (Sec07CylChart (I := I) (N := M) (H := H) G
        (rescaledSliceMetric (S := S) (T := T) lam)
        (rescaledSlicePotential (S := S) (K := K) z lam) j₁ s)}) :
    chartRadius (S := S) (K := K) (T := T) G z lam j₂ ≤
      chartRadius (S := S) (K := K) (T := T) G z lam j₁ := by
  let S2 : Set ℝ := {s : ℝ | 0 ≤ s ∧
    Nonempty (Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) lam)
      (rescaledSlicePotential (S := S) (K := K) z lam) j₂ s)}
  unfold chartRadius
  change sSup S2 ≤ _
  by_cases hne : S2.Nonempty
  · refine Real.sSup_le ?_ (Real.sSup_nonneg (fun s hs => hs.1))
    intro s hs
    rcases hs with ⟨hs0, ⟨ch⟩⟩
    have hsub : s ∈ {r : ℝ | 0 ≤ r ∧
        Nonempty (Sec07CylChart (I := I) (N := M) (H := H) G
          (rescaledSliceMetric (S := S) (T := T) lam)
          (rescaledSlicePotential (S := S) (K := K) z lam) j₁ r)} := by
      refine ⟨hs0, ⟨{
        U := ch.U
        contains := ch.contains
        invariant := ch.invariant
        F := ch.F
        hF := ch.hF
        himm := ch.himm
        hχ := ch.hχ
        fibers := ch.fibers
        error_bound := fun p hp => ?_
      }⟩⟩
      have herr_le : chartError ch.F (rescaledSliceMetric (S := S) (T := T) lam)
          (rescaledSlicePotential (S := S) (K := K) z lam) G.c ch.hF ch.himm ch.hχ j₁ p ≤
          chartError ch.F (rescaledSliceMetric (S := S) (T := T) lam)
          (rescaledSlicePotential (S := S) (K := K) z lam) G.c ch.hF ch.himm ch.hχ j₂ p := by
        unfold chartError metricJetError potentialJetError scalarJetNormAt scalarCovJetNorm
          covTensorJetNorm DifferentialGeometry.CheegerGromovCompactness.tensor02CovDerivNormWith
        exact add_le_add
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hj))
            (fun _ _ _ => Real.sqrt_nonneg _))
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hj))
            (fun _ _ _ => Real.sqrt_nonneg _))
      exact le_trans herr_le (ch.error_bound p hp)
    exact le_csSup hBdd hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact Real.sSup_nonneg (fun s hs => hs.1)

/-- Exact identification `sec07EntropyDrop z (Real.exp (-s)) = properDelta G z s`. -/
lemma sec08_sec07EntropyDrop_exp_neg_eq_properDelta
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (G : CylDeckGroup.{u}) (z : TerminalKernel S K) (s : ℝ) :
    sec07EntropyDrop (S := S) (K := K) z (Real.exp (-s)) =
      properDelta (S := S) (K := K) G z s := by
  unfold sec07EntropyDrop properDelta properD
  have h1 : Real.exp (-(s + Real.log 2)) = Real.exp (-s) / 2 := by
    rw [show -(s + Real.log 2) = -s + (-Real.log 2) by ring, Real.exp_add,
      Real.exp_neg (Real.log 2), Real.exp_log (by norm_num), div_eq_mul_inv]
  have h2 : Real.exp (-(s - Real.log 2)) = 2 * Real.exp (-s) := by
    rw [show -(s - Real.log 2) = -s + Real.log 2 by ring, Real.exp_add,
      Real.exp_log (by norm_num), mul_comm]
  rw [← h1, ← h2]
  ring

/-- Non-circular derivation of `fast_chart_growth` (`chartRadius G z (e^{-s}) j / √(log s) → ∞`
for EVERY `j : ℕ`) directly from `ThmProperEntropyRadiusStatement`, Section-7 admissibility
boundedness for `j < 5`, and super-polynomial decay `∀ N, D(s) = O(s^{-N})`. -/
theorem sec08_fast_chart_growth_of_entropy_decay
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    (G : CylDeckGroup.{u}) (z : TerminalKernel S K)
    (hk : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hdens : HasSmoothDensity (S := S) (K := K) z)
    (htan : HasCylindricalTangentAtAllScales (S := S) (K := K) G z)
    (hER : ThmProperEntropyRadiusStatement (S := S) (K := K))
    (hBdd : ∀ j : ℕ, j < 5 → ∀ᶠ s : ℝ in atTop,
      BddAbove {r : ℝ | 0 ≤ r ∧
        Nonempty (Sec07CylChart (I := I) (N := M) (H := H) G
          (rescaledSliceMetric (S := S) (T := T) (Real.exp (-s)))
          (rescaledSlicePotential (S := S) (K := K) z (Real.exp (-s))) j r)})
    (hD_poly : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in atTop,
      0 ≤ properD (S := S) (K := K) G z s ∧
      properD (S := S) (K := K) G z s ≤ C * Real.rpow s (-(N : ℝ))) :
    ∀ j : ℕ, Tendsto
      (fun s : ℝ => chartRadius (S := S) (K := K) G z (Real.exp (-s)) j /
        Real.sqrt (Real.log s)) atTop atTop := by
  intro j
  rw [Filter.tendsto_atTop_atTop]
  intro M_bd
  by_contra! hnot
  let T_off : ℝ := max 2 (1 - Real.log T)
  let s_seq : ℕ → ℝ := fun i => Classical.choose (hnot (max (i : ℝ) T_off))
  have hs_ge_i : ∀ i : ℕ, (i : ℝ) ≤ s_seq i := fun i =>
    le_trans (le_max_left _ _) (Classical.choose_spec (hnot (max (i : ℝ) T_off))).1
  have hs_ge_T : ∀ i : ℕ, T_off ≤ s_seq i := fun i =>
    le_trans (le_max_right _ _) (Classical.choose_spec (hnot (max (i : ℝ) T_off))).1
  have hs_lt : ∀ i : ℕ,
      chartRadius (S := S) (K := K) G z (Real.exp (-s_seq i)) j /
        Real.sqrt (Real.log (s_seq i)) < M_bd := fun i =>
    (Classical.choose_spec (hnot (max (i : ℝ) T_off))).2
  have hs_tend : Tendsto s_seq atTop atTop :=
    tendsto_atTop_mono hs_ge_i tendsto_natCast_atTop_atTop
  let lam : ℕ → ℝ := fun i => Real.exp (-s_seq i)
  have hlam_mem : ∀ i : ℕ, 0 < lam i ∧ lam i < T := fun i => by
    refine ⟨Real.exp_pos _, ?_⟩
    have h1 : 1 - Real.log T ≤ s_seq i := le_trans (le_max_right _ _) (hs_ge_T i)
    have hlt : -s_seq i < Real.log T := by linarith
    calc lam i = Real.exp (-s_seq i) := rfl
      _ < Real.exp (Real.log T) := Real.exp_lt_exp.mpr hlt
      _ = T := Real.exp_log hT
  have hlam_tend : Tendsto lam atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs_tend)
  obtain ⟨i0, hi0⟩ := hER (1 / 2) (max j 5) (by norm_num) (by norm_num) (le_max_right j 5)
    z G lam hk hdens hlam_mem hlam_tend (htan lam hlam_mem hlam_tend)
  let N : ℕ := Nat.ceil ((max M_bd 0 + 1) ^ 2) + 1
  have hN_gt : (max M_bd 0 + 1) ^ 2 ≤ (N : ℝ) - 1 := by
    have h1 : (max M_bd 0 + 1) ^ 2 ≤ (Nat.ceil ((max M_bd 0 + 1) ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) - 1 = (Nat.ceil ((max M_bd 0 + 1) ^ 2) : ℝ) := by
      dsimp only [N]; push_cast; ring
    linarith
  obtain ⟨C_N, hCN_nn, hDN⟩ := hD_poly N
  obtain ⟨s_DN, hs_DN⟩ := eventually_atTop.1 hDN
  let C1 : ℝ := max (C_N * 2 ^ N) 1
  have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let s_req : ℝ := max (max (s_DN + Real.log 2) (2 * Real.log 2)) (max C1 3)
  have hs_ev1 : ∃ i1 : ℕ, i0 ≤ i1 ∧ s_req ≤ s_seq i1 ∧
      (j < 5 → ∃ _ : Unit, BddAbove {r : ℝ | 0 ≤ r ∧
        Nonempty (Sec07CylChart (I := I) (N := M) (H := H) G
          (rescaledSliceMetric (S := S) (T := T) (lam i1))
          (rescaledSlicePotential (S := S) (K := K) z (lam i1)) j r)}) := by
    by_cases hj5 : j < 5
    · obtain ⟨s_bdd, hs_bdd⟩ := eventually_atTop.1 (hBdd j hj5)
      obtain ⟨i_req, hi_req⟩ := eventually_atTop.1 (hs_tend.eventually_ge_atTop (max s_req s_bdd))
      let i1 := max i0 i_req
      have hi1_req := hi_req i1 (le_max_right _ _)
      exact ⟨i1, le_max_left _ _, le_trans (le_max_left _ _) hi1_req,
        fun _ => ⟨(), hs_bdd (s_seq i1) (le_trans (le_max_right _ _) hi1_req)⟩⟩
    · obtain ⟨i_req, hi_req⟩ := eventually_atTop.1 (hs_tend.eventually_ge_atTop s_req)
      let i1 := max i0 i_req
      exact ⟨i1, le_max_left _ _, hi_req i1 (le_max_right _ _), fun h => absurd h hj5⟩
  obtain ⟨i1, hi1_0, hs_i1, hbdd_i1⟩ := hs_ev1
  have hER_i1 := hi0 i1 hi1_0
  have hΔ_pos : 0 < properDelta (S := S) (K := K) G z (s_seq i1) := by
    rw [← sec08_sec07EntropyDrop_exp_neg_eq_properDelta G z (s_seq i1)]
    exact hER_i1.1
  have hcr_ge : (1 / 2 : ℝ) * entropyDropE (properDelta (S := S) (K := K) G z (s_seq i1)) ≤
      chartRadius (S := S) (K := K) G z (Real.exp (-s_seq i1)) j := by
    rw [← sec08_sec07EntropyDrop_exp_neg_eq_properDelta G z (s_seq i1)]
    have h1 := hER_i1.2
    norm_num at h1 ⊢
    by_cases hj5 : j < 5
    · have hmj : max j 5 = 5 := max_eq_right hj5.le
      rw [hmj] at h1
      exact le_trans h1 (sec08_chartRadius_mono G z (lam i1) hj5.le (hbdd_i1 hj5).choose_spec)
    · have hmj : max j 5 = j := max_eq_left (not_lt.mp hj5)
      rwa [hmj] at h1
  have hs_1 : s_DN ≤ s_seq i1 - Real.log 2 := by
    have : s_DN + Real.log 2 ≤ s_seq i1 :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs_i1
    linarith
  have hs_2 : s_DN ≤ s_seq i1 + Real.log 2 := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hs_half : s_seq i1 / 2 ≤ s_seq i1 - Real.log 2 := by
    have : 2 * Real.log 2 ≤ s_seq i1 :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs_i1
    linarith
  have hs_C1 : C1 ≤ s_seq i1 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs_i1
  have hs_3 : 3 ≤ s_seq i1 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs_i1
  have hs_pos : 0 < s_seq i1 := by linarith
  have hD_add_nn : 0 ≤ properD (S := S) (K := K) G z (s_seq i1 + Real.log 2) :=
    (hs_DN (s_seq i1 + Real.log 2) hs_2).1
  have hD_sub_le : properD (S := S) (K := K) G z (s_seq i1 - Real.log 2) ≤
      C_N * Real.rpow (s_seq i1 - Real.log 2) (-(N : ℝ)) :=
    (hs_DN (s_seq i1 - Real.log 2) hs_1).2
  have hΔ_le : properDelta (S := S) (K := K) G z (s_seq i1) ≤
      C1 * (s_seq i1 ^ N)⁻¹ := by
    have h_sub_anti : Real.rpow (s_seq i1 - Real.log 2) (-(N : ℝ)) ≤
        Real.rpow (s_seq i1 / 2) (-(N : ℝ)) :=
      sec08_rpow_anti_of_nonpos (by linarith) hs_half
        (by linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity])
    have h_half_eq : Real.rpow (s_seq i1 / 2) (-(N : ℝ)) = 2 ^ N * (s_seq i1 ^ N)⁻¹ := by
      rw [sec08_rpow_neg_nat_of_pos (by linarith : 0 < s_seq i1 / 2) N, div_pow, inv_div]
      ring
    have h_delta_le_sub : properDelta (S := S) (K := K) G z (s_seq i1) ≤
        properD (S := S) (K := K) G z (s_seq i1 - Real.log 2) := by
      unfold properDelta; linarith
    have hC_le : C_N * 2 ^ N ≤ C1 := le_max_left _ _
    calc properDelta (S := S) (K := K) G z (s_seq i1)
        ≤ C_N * (2 ^ N * (s_seq i1 ^ N)⁻¹) :=
            le_trans h_delta_le_sub (le_trans hD_sub_le
              (mul_le_mul_of_nonneg_left (h_sub_anti.trans_eq h_half_eq) hCN_nn))
      _ = (C_N * 2 ^ N) * (s_seq i1 ^ N)⁻¹ := by ring
      _ ≤ C1 * (s_seq i1 ^ N)⁻¹ := mul_le_mul_of_nonneg_right hC_le (by positivity)
  have hinv_ge : s_seq i1 ^ N / C1 ≤ 1 / properDelta (S := S) (K := K) G z (s_seq i1) := by
    have hpos_rhs : 0 < C1 * (s_seq i1 ^ N)⁻¹ := by positivity
    calc s_seq i1 ^ N / C1 = (C1 * (s_seq i1 ^ N)⁻¹)⁻¹ := by field_simp [hC1_pos.ne']
      _ ≤ (properDelta (S := S) (K := K) G z (s_seq i1))⁻¹ :=
          inv_anti₀ hΔ_pos hΔ_le
      _ = 1 / properDelta (S := S) (K := K) G z (s_seq i1) := (one_div _).symm
  have hlog_ge : (max M_bd 0 + 1) ^ 2 * Real.log (s_seq i1) ≤
      Real.log (1 / properDelta (S := S) (K := K) G z (s_seq i1)) := by
    have hlog_mono : Real.log (s_seq i1 ^ N / C1) ≤
        Real.log (1 / properDelta (S := S) (K := K) G z (s_seq i1)) :=
      Real.log_le_log (by positivity) hinv_ge
    rw [Real.log_div (pow_ne_zero N hs_pos.ne') hC1_pos.ne', Real.log_pow] at hlog_mono
    have hlogC1 : Real.log C1 ≤ Real.log (s_seq i1) := Real.log_le_log hC1_pos hs_C1
    have hlog_pos : 0 ≤ Real.log (s_seq i1) := Real.log_nonneg (by linarith)
    calc (max M_bd 0 + 1) ^ 2 * Real.log (s_seq i1)
        ≤ ((N : ℝ) - 1) * Real.log (s_seq i1) := mul_le_mul_of_nonneg_right hN_gt hlog_pos
      _ = (N : ℝ) * Real.log (s_seq i1) - Real.log (s_seq i1) := by ring
      _ ≤ (N : ℝ) * Real.log (s_seq i1) - Real.log C1 := by linarith
      _ ≤ Real.log (1 / properDelta (S := S) (K := K) G z (s_seq i1)) := hlog_mono
  have hlog_pos : 0 < Real.log (s_seq i1) := Real.log_pos (by linarith)
  have hE_ge : (max M_bd 0 + 1) * Real.sqrt (Real.log (s_seq i1)) ≤
      (1 / 2 : ℝ) * entropyDropE (properDelta (S := S) (K := K) G z (s_seq i1)) := by
    unfold entropyDropE
    have hr : (1 / 2 : ℝ) * (2 * Real.sqrt (Real.log (1 / properDelta (S := S) (K := K) G z
        (s_seq i1)))) = Real.sqrt (Real.log (1 / properDelta (S := S) (K := K) G z
        (s_seq i1))) := by ring
    rw [hr]
    have hsq_eq : (max M_bd 0 + 1) * Real.sqrt (Real.log (s_seq i1)) =
        Real.sqrt ((max M_bd 0 + 1) ^ 2 * Real.log (s_seq i1)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hsq_eq]
    exact Real.sqrt_le_sqrt hlog_ge
  have hdiv_ge : max M_bd 0 + 1 ≤
      chartRadius (S := S) (K := K) G z (Real.exp (-s_seq i1)) j /
        Real.sqrt (Real.log (s_seq i1)) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
    exact le_trans hE_ge hcr_ge
  have hcontr := lt_of_le_of_lt hdiv_ge (hs_lt i1)
  linarith [le_max_left M_bd 0]

/-- Algebraic Riccati reduction from `LemMomentTwoEstimates` (`a, N, X`) and decay exponents
`(α_a, α_N, α_X)` with `η₀ > 0` absorbing `(1 + L)^A`: derives `Sec08MomentRiccatiInputWith u γ`.
-/
theorem sec08_riccati_of_momentTwoEstimates {u u' a N X : ℝ → ℝ}
    {s0 c₁ η₀ γ C_M B_a B_N B_X α_a α_N α_X : ℝ}
    (hs0 : 1 ≤ s0) (hc1 : 2 < c₁) (_hη0 : 0 < η₀) (hγ0 : 0 < γ)
    (hCM : 0 ≤ C_M) (hBa : 0 ≤ B_a) (hBN : 0 ≤ B_N) (hBX : 0 ≤ B_X)
    (_hαa : 0 < α_a) (hαN : 0 < α_N) (_hαX : 0 < α_X)
    (hη_small : η₀ ≤ α_a ∧ η₀ + α_a ≤ 2 * α_N ∧ η₀ + α_a ≤ c₁)
    (hExp1 : 2 + γ + η₀ ≤ 3 * α_a)
    (hExp2 : 2 + γ + η₀ ≤ α_a + α_N)
    (hExp3 : 2 + γ + η₀ ≤ 2 * α_N)
    (hExp4 : 2 + γ + η₀ ≤ α_X + α_a)
    (hExp5 : 2 + γ + η₀ ≤ α_X + α_N)
    (hExp6 : 2 + γ + η₀ ≤ 2 * α_X)
    (hExp7 : 2 + γ + η₀ ≤ α_X + c₁ / 2)
    (hExp8 : 2 + γ + η₀ ≤ 1 + c₁)
    (_hExp9 : 2 + γ + η₀ ≤ α_a + 2 * α_N)
    (_hExp10 : 2 + γ + η₀ ≤ α_a + c₁)
    (hbound : ∀ s : ℝ, s0 ≤ s →
      HasDerivAt u (u' s) s ∧
      |a s| ≤ B_a * Real.rpow s (-α_a) ∧
      0 ≤ N s ∧ N s ≤ B_N * Real.rpow s (-α_N) ∧
      0 ≤ X s ∧ X s ≤ B_X * Real.rpow s (-α_X) ∧
      |u s - a s| ≤ C_M * Real.rpow s η₀ * (a s ^ 2 + N s ^ 2 + Real.rpow s (-c₁)) ∧
      |u' s + 4 * a s ^ 2| ≤ C_M * Real.rpow s η₀ *
        (|a s| ^ 3 + |a s| * N s + N s ^ 2 + X s * (|a s| + N s) +
          X s ^ 2 + X s * Real.rpow s (-c₁ / 2) + Real.rpow s (-1 - c₁))) :
    Sec08MomentRiccatiInputWith u γ := by
  let B_u : ℝ := C_M * (B_a ^ 2 + B_N ^ 2 + 1)
  let B_sum : ℝ := 2 * B_a + B_u
  let C_tot : ℝ := C_M * (B_a ^ 3 + B_a * B_N + B_N ^ 2 + B_X * (B_a + B_N) +
    B_X ^ 2 + B_X + 1) + 4 * B_sum * B_u
  have hBu_nn : 0 ≤ B_u := by dsimp only [B_u]; positivity
  have hBsum_nn : 0 ≤ B_sum := by dsimp only [B_sum]; positivity
  refine ⟨s0, C_tot, lt_of_lt_of_le zero_lt_one hs0, hγ0, by positivity, fun s hs => ?_⟩
  have hs1 : 1 ≤ s := le_trans hs0 hs
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  obtain ⟨hu_der, ha, hN_nn, hN, hX_nn, hX, hua, hup⟩ := hbound s hs
  have hrp2a : Real.rpow s (-α_a) ^ 2 = Real.rpow s (-(2 * α_a)) := by
    change (s ^ (-α_a)) ^ 2 = s ^ (-(2 * α_a))
    rw [← Real.rpow_two, ← Real.rpow_mul hs_pos.le]; congr 1; ring
  have hrp2N : Real.rpow s (-α_N) ^ 2 = Real.rpow s (-(2 * α_N)) := by
    change (s ^ (-α_N)) ^ 2 = s ^ (-(2 * α_N))
    rw [← Real.rpow_two, ← Real.rpow_mul hs_pos.le]; congr 1; ring
  have hrp2X : Real.rpow s (-α_X) ^ 2 = Real.rpow s (-(2 * α_X)) := by
    change (s ^ (-α_X)) ^ 2 = s ^ (-(2 * α_X))
    rw [← Real.rpow_two, ← Real.rpow_mul hs_pos.le]; congr 1; ring
  have hrp3a : Real.rpow s (-α_a) ^ 3 = Real.rpow s (-(3 * α_a)) := by
    change (s ^ (-α_a)) ^ (3 : ℕ) = s ^ (-(3 * α_a))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; congr 1; ring
  have ha_sq : a s ^ 2 ≤ B_a ^ 2 * Real.rpow s (-(2 * α_a)) := by
    rw [← sq_abs (a s), ← hrp2a, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hN_sq : N s ^ 2 ≤ B_N ^ 2 * Real.rpow s (-(2 * α_N)) := by
    rw [← hrp2N, ← mul_pow]; exact pow_le_pow_left₀ hN_nn hN 2
  have hua_abs_1 : |u s - a s| ≤ B_u * Real.rpow s (-α_a) := by
    have hηa : η₀ - 2 * α_a ≤ -α_a := by linarith [hη_small.1]
    have hηN : η₀ - 2 * α_N ≤ -α_a := by linarith [hη_small.2.1]
    have hηc : η₀ - c₁ ≤ -α_a := by linarith [hη_small.2.2]
    have ht1 : Real.rpow s η₀ * Real.rpow s (-(2 * α_a)) ≤ Real.rpow s (-α_a) := by
      rw [sec08_rpow_add_of_pos hs_pos]; exact Real.rpow_le_rpow_of_exponent_le hs1 hηa
    have ht2 : Real.rpow s η₀ * Real.rpow s (-(2 * α_N)) ≤ Real.rpow s (-α_a) := by
      rw [sec08_rpow_add_of_pos hs_pos]; exact Real.rpow_le_rpow_of_exponent_le hs1 hηN
    have ht3 : Real.rpow s η₀ * Real.rpow s (-c₁) ≤ Real.rpow s (-α_a) := by
      rw [sec08_rpow_add_of_pos hs_pos]; exact Real.rpow_le_rpow_of_exponent_le hs1 hηc
    calc |u s - a s| ≤ C_M * Real.rpow s η₀ * (a s ^ 2 + N s ^ 2 + Real.rpow s (-c₁)) := hua
      _ ≤ C_M * Real.rpow s η₀ * (B_a ^ 2 * Real.rpow s (-(2 * α_a)) +
            B_N ^ 2 * Real.rpow s (-(2 * α_N)) + Real.rpow s (-c₁)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha_sq hN_sq) le_rfl)
            (mul_nonneg hCM (Real.rpow_nonneg hs_pos.le _))
      _ = C_M * (B_a ^ 2 * (Real.rpow s η₀ * Real.rpow s (-(2 * α_a))) +
            B_N ^ 2 * (Real.rpow s η₀ * Real.rpow s (-(2 * α_N))) +
            Real.rpow s η₀ * Real.rpow s (-c₁)) := by ring
      _ ≤ C_M * (B_a ^ 2 * Real.rpow s (-α_a) + B_N ^ 2 * Real.rpow s (-α_a) +
            Real.rpow s (-α_a)) := by gcongr
      _ = B_u * Real.rpow s (-α_a) := by dsimp only [B_u]; ring
  have hsum_ua : |u s + a s| ≤ B_sum * Real.rpow s (-α_a) := by
    have htri : |u s + a s| ≤ |u s - a s| + 2 * |a s| := by
      have hid : u s + a s = (u s - a s) + 2 * a s := by ring
      calc |u s + a s| = |(u s - a s) + 2 * a s| := by rw [← hid]
        _ ≤ |u s - a s| + |2 * a s| := abs_add_le _ _
        _ = |u s - a s| + 2 * |a s| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 := mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [B_sum]; linarith
  have hdiff_sq : 4 * (|u s - a s| * |u s + a s|) ≤
      4 * B_sum * B_u * Real.rpow s (-(2 + γ)) := by
    have hex1 : Real.rpow s η₀ * Real.rpow s (-(3 * α_a)) ≤ Real.rpow s (-(2 + γ)) := by
      rw [sec08_rpow_add_of_pos hs_pos]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith [hExp1])
    have hex2 : Real.rpow s η₀ * Real.rpow s (-(α_a + 2 * α_N)) ≤ Real.rpow s (-(2 + γ)) := by
      rw [sec08_rpow_add_of_pos hs_pos]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
    have hex3 : Real.rpow s η₀ * Real.rpow s (-(α_a + c₁)) ≤ Real.rpow s (-(2 + γ)) := by
      rw [sec08_rpow_add_of_pos hs_pos]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
    have h_ua_prod : |u s - a s| * |u s + a s| ≤
        B_sum * C_M * (B_a ^ 2 * (Real.rpow s η₀ * Real.rpow s (-(3 * α_a))) +
          B_N ^ 2 * (Real.rpow s η₀ * Real.rpow s (-(α_a + 2 * α_N))) +
          Real.rpow s η₀ * Real.rpow s (-(α_a + c₁))) := by
      have hm := mul_le_mul hua hsum_ua (abs_nonneg _)
        (mul_nonneg (mul_nonneg hCM (Real.rpow_nonneg hs_pos.le _))
          (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg hs_pos.le _)))
      have h1 : a s ^ 2 + N s ^ 2 + Real.rpow s (-c₁) ≤
          B_a ^ 2 * Real.rpow s (-(2 * α_a)) + B_N ^ 2 * Real.rpow s (-(2 * α_N)) +
            Real.rpow s (-c₁) := add_le_add (add_le_add ha_sq hN_sq) le_rfl
      have hm2 : (C_M * Real.rpow s η₀ * (a s ^ 2 + N s ^ 2 + Real.rpow s (-c₁))) *
            (B_sum * Real.rpow s (-α_a)) ≤
          (C_M * Real.rpow s η₀ * (B_a ^ 2 * Real.rpow s (-(2 * α_a)) +
            B_N ^ 2 * Real.rpow s (-(2 * α_N)) + Real.rpow s (-c₁))) *
            (B_sum * Real.rpow s (-α_a)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (mul_nonneg hCM (Real.rpow_nonneg hs_pos.le _)))
          (mul_nonneg hBsum_nn (Real.rpow_nonneg hs_pos.le _))
      have ha2a : Real.rpow s (-(2 * α_a)) * Real.rpow s (-α_a) = Real.rpow s (-(3 * α_a)) := by
        rw [sec08_rpow_add_of_pos hs_pos]; congr 1; ring
      have ha2N : Real.rpow s (-(2 * α_N)) * Real.rpow s (-α_a) =
          Real.rpow s (-(α_a + 2 * α_N)) := by
        rw [sec08_rpow_add_of_pos hs_pos]; congr 1; ring
      have hac1 : Real.rpow s (-c₁) * Real.rpow s (-α_a) = Real.rpow s (-(α_a + c₁)) := by
        rw [sec08_rpow_add_of_pos hs_pos]; congr 1; ring
      refine (hm.trans hm2).trans_eq ?_
      rw [← ha2a, ← ha2N, ← hac1]; ring
    have h4step : 4 * (|u s - a s| * |u s + a s|) ≤
        4 * (B_sum * C_M * (B_a ^ 2 * Real.rpow s (-(2 + γ)) +
          B_N ^ 2 * Real.rpow s (-(2 + γ)) + Real.rpow s (-(2 + γ)))) := by
      have h_in : B_a ^ 2 * (Real.rpow s η₀ * Real.rpow s (-(3 * α_a))) +
            B_N ^ 2 * (Real.rpow s η₀ * Real.rpow s (-(α_a + 2 * α_N))) +
            Real.rpow s η₀ * Real.rpow s (-(α_a + c₁)) ≤
          B_a ^ 2 * Real.rpow s (-(2 + γ)) +
            B_N ^ 2 * Real.rpow s (-(2 + γ)) + Real.rpow s (-(2 + γ)) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hex1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hex2 (sq_nonneg _))) hex3
      exact mul_le_mul_of_nonneg_left
        (le_trans h_ua_prod (mul_le_mul_of_nonneg_left h_in (mul_nonneg hBsum_nn hCM)))
        (by norm_num)
    refine h4step.trans_eq ?_
    dsimp only [B_u]; ring
  have hup_bd : |u' s + 4 * a s ^ 2| ≤
      C_M * (B_a ^ 3 + B_a * B_N + B_N ^ 2 + B_X * (B_a + B_N) + B_X ^ 2 + B_X + 1) *
        Real.rpow s (-(2 + γ)) := by
    have hη_nn : 0 ≤ Real.rpow s η₀ := Real.rpow_nonneg hs_pos.le _
    have hterm1 : Real.rpow s η₀ * |a s| ^ 3 ≤ B_a ^ 3 * Real.rpow s (-(2 + γ)) := by
      have ha3 : |a s| ^ 3 ≤ B_a ^ 3 * Real.rpow s (-(3 * α_a)) := by
        rw [← hrp3a, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha 3
      calc Real.rpow s η₀ * |a s| ^ 3
          ≤ B_a ^ 3 * (Real.rpow s η₀ * Real.rpow s (-(3 * α_a))) :=
              (mul_le_mul_of_nonneg_left ha3 hη_nn).trans_eq (by ring)
        _ ≤ B_a ^ 3 * Real.rpow s (-(2 + γ)) :=
            mul_le_mul_of_nonneg_left
              (by rw [sec08_rpow_add_of_pos hs_pos]
                  exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith [hExp1]))
              (by positivity)
    have hterm2 : Real.rpow s η₀ * (|a s| * N s) ≤ B_a * B_N * Real.rpow s (-(2 + γ)) := by
      have hpow : Real.rpow s (-α_a) * Real.rpow s (-α_N) = Real.rpow s (-(α_a + α_N)) := by
        rw [sec08_rpow_add_of_pos hs_pos]; congr 1; ring
      have h12 : |a s| * N s ≤ (B_a * B_N) * Real.rpow s (-(α_a + α_N)) :=
        (mul_le_mul ha hN hN_nn (mul_nonneg hBa (Real.rpow_nonneg hs_pos.le _))).trans_eq
          (by rw [← hpow]; ring)
      calc Real.rpow s η₀ * (|a s| * N s)
          ≤ B_a * B_N * (Real.rpow s η₀ * Real.rpow s (-(α_a + α_N))) :=
              (mul_le_mul_of_nonneg_left h12 hη_nn).trans_eq (by ring)
        _ ≤ B_a * B_N * Real.rpow s (-(2 + γ)) :=
            mul_le_mul_of_nonneg_left
              (by rw [sec08_rpow_add_of_pos hs_pos]
                  exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith [hExp2]))
              (by positivity)
    have hterm3 : Real.rpow s η₀ * N s ^ 2 ≤ B_N ^ 2 * Real.rpow s (-(2 + γ)) := by
      calc Real.rpow s η₀ * N s ^ 2
          ≤ B_N ^ 2 * (Real.rpow s η₀ * Real.rpow s (-(2 * α_N))) :=
              (mul_le_mul_of_nonneg_left hN_sq hη_nn).trans_eq (by ring)
        _ ≤ B_N ^ 2 * Real.rpow s (-(2 + γ)) :=
            mul_le_mul_of_nonneg_left
              (by rw [sec08_rpow_add_of_pos hs_pos]
                  exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith [hExp3]))
              (by positivity)
    have hterm4 : Real.rpow s η₀ * (X s * |a s|) ≤ B_X * B_a * Real.rpow s (-(2 + γ)) := by
      have hpow : Real.rpow s (-α_X) * Real.rpow s (-α_a) = Real.rpow s (-(α_X + α_a)) := by
        rw [sec08_rpow_add_of_pos hs_pos]; congr 1; ring
      have h12 : X s * |a s| ≤ B_X * B_a * Real.rpow s (-(α_X + α_a)) :=
        (mul_le_mul hX ha (abs_nonneg _) (mul_nonneg hBX (Real.rpow_nonneg hs_pos.le _))).trans_eq
          (by rw [← hpow]; ring)
      calc Real.rpow s η₀ * (X s * |a s|)
          ≤ B_X * B_a * (Real.rpow s η₀ * Real.rpow s (-(α_X + α_a))) :=
              (mul_le_mul_of_nonneg_left h12 hη_nn).trans_eq (by ring)
        _ ≤ B_X * B_a * Real.rpow s (-(2 + γ)) :=
            mul_le_mul_of_nonneg_left
              (by rw [sec08_rpow_add_of_pos hs_pos]
                  exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith [hExp4]))
              (by positivity)
    have hterm5 : Real.rpow s η₀ * (X s * N s) ≤ B_X * B_N * Real.rpow s (-(2 + γ)) := by
      have hpow : Real.rpow s (-α_X) * Real.rpow s (-α_N) = Real.rpow s (-(α_X + α_N)) := by
        rw [sec08_rpow_add_of_pos hs_pos]; congr 1; ring
      have h12 : X s * N s ≤ B_X * B_N * Real.rpow s (-(α_X + α_N)) :=
        (mul_le_mul hX hN hN_nn (mul_nonneg hBX (Real.rpow_nonneg hs_pos.le _))).trans_eq
          (by rw [← hpow]; ring)
      calc Real.rpow s η₀ * (X s * N s)
          ≤ B_X * B_N * (Real.rpow s η₀ * Real.rpow s (-(α_X + α_N))) :=
              (mul_le_mul_of_nonneg_left h12 hη_nn).trans_eq (by ring)
        _ ≤ B_X * B_N * Real.rpow s (-(2 + γ)) :=
            mul_le_mul_of_nonneg_left
              (by rw [sec08_rpow_add_of_pos hs_pos]
                  exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith [hExp5]))
              (by positivity)
    have hterm6 : Real.rpow s η₀ * X s ^ 2 ≤ B_X ^ 2 * Real.rpow s (-(2 + γ)) := by
      have hX_sq : X s ^ 2 ≤ B_X ^ 2 * Real.rpow s (-(2 * α_X)) := by
        rw [← hrp2X, ← mul_pow]; exact pow_le_pow_left₀ hX_nn hX 2
      calc Real.rpow s η₀ * X s ^ 2
          ≤ B_X ^ 2 * (Real.rpow s η₀ * Real.rpow s (-(2 * α_X))) :=
              (mul_le_mul_of_nonneg_left hX_sq hη_nn).trans_eq (by ring)
        _ ≤ B_X ^ 2 * Real.rpow s (-(2 + γ)) :=
            mul_le_mul_of_nonneg_left
              (by rw [sec08_rpow_add_of_pos hs_pos]
                  exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith [hExp6]))
              (by positivity)
    have hterm7 : Real.rpow s η₀ * (X s * Real.rpow s (-c₁ / 2)) ≤
        B_X * Real.rpow s (-(2 + γ)) := by
      have hpow : Real.rpow s (-α_X) * Real.rpow s (-c₁ / 2) =
          Real.rpow s (-(α_X + c₁ / 2)) := by
        rw [sec08_rpow_add_of_pos hs_pos]; congr 1; ring
      have h12 : X s * Real.rpow s (-c₁ / 2) ≤ B_X * Real.rpow s (-(α_X + c₁ / 2)) := by
        calc X s * Real.rpow s (-c₁ / 2)
            ≤ (B_X * Real.rpow s (-α_X)) * Real.rpow s (-c₁ / 2) :=
              mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hs_pos.le _)
          _ = B_X * (Real.rpow s (-α_X) * Real.rpow s (-c₁ / 2)) := by ring
          _ = B_X * Real.rpow s (-(α_X + c₁ / 2)) := by rw [hpow]
      calc Real.rpow s η₀ * (X s * Real.rpow s (-c₁ / 2))
          ≤ B_X * (Real.rpow s η₀ * Real.rpow s (-(α_X + c₁ / 2))) :=
              (mul_le_mul_of_nonneg_left h12 hη_nn).trans_eq (by ring)
        _ ≤ B_X * Real.rpow s (-(2 + γ)) :=
            mul_le_mul_of_nonneg_left
              (by rw [sec08_rpow_add_of_pos hs_pos]
                  exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith [hExp7]))
              (by positivity)
    have hterm8 : Real.rpow s η₀ * Real.rpow s (-1 - c₁) ≤ Real.rpow s (-(2 + γ)) := by
      rw [sec08_rpow_add_of_pos hs_pos, show η₀ + (-1 - c₁) = -(1 + c₁ - η₀) by ring]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
    have h_dist : C_M * Real.rpow s η₀ * (|a s| ^ 3 + |a s| * N s + N s ^ 2 +
        X s * (|a s| + N s) + X s ^ 2 + X s * Real.rpow s (-c₁ / 2) + Real.rpow s (-1 - c₁)) =
        C_M * (Real.rpow s η₀ * |a s| ^ 3 + Real.rpow s η₀ * (|a s| * N s) +
          Real.rpow s η₀ * N s ^ 2 + Real.rpow s η₀ * (X s * |a s|) +
          Real.rpow s η₀ * (X s * N s) + Real.rpow s η₀ * X s ^ 2 +
          Real.rpow s η₀ * (X s * Real.rpow s (-c₁ / 2)) +
          Real.rpow s η₀ * Real.rpow s (-1 - c₁)) := by ring
    refine le_trans hup ?_
    rw [h_dist]
    have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4) hterm5) hterm6) hterm7) hterm8
    refine (mul_le_mul_of_nonneg_left hsum hCM).trans_eq ?_
    ring
  have hu_der_eq : HasDerivAt u (deriv u s) s := by rwa [hu_der.deriv]
  refine ⟨hu_der_eq, ?_⟩
  rw [hu_der.deriv]
  have htri : |u' s + 4 * u s ^ 2| ≤ |u' s + 4 * a s ^ 2| + 4 * (|u s - a s| * |u s + a s|) := by
    have hid : u' s + 4 * u s ^ 2 = (u' s + 4 * a s ^ 2) + 4 * ((u s - a s) * (u s + a s)) := by
      ring
    calc |u' s + 4 * u s ^ 2|
        ≤ |u' s + 4 * a s ^ 2| + |4 * ((u s - a s) * (u s + a s))| := by
            rw [hid]; exact abs_add_le _ _
      _ = |u' s + 4 * a s ^ 2| + 4 * (|u s - a s| * |u s + a s|) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  refine le_trans htri ((add_le_add hup_bd hdiff_sq).trans_eq ?_)
  dsimp only [C_tot]
  ring

/-- Fast-branch `ℕ`-induction proving `∀ N : ℕ, ∃ C ≥ 0, ∀ᶠ s, |D s| ≤ C s^{-N} ∧ |u s| ≤ C s^{-N}`
from base bounds `D = O(s^{-b0})` (`0 < b0`), `|u| = O(s^{-p0})` (`1 < p0`), the Section-7 chart
entropy-budget step, and the cutoff-transfer step (`p ↦ 2 p - 1/2`). -/
theorem sec08_fast_iteration_induction {D u : ℝ → ℝ} {s0 b0 p0 C0_D C0_u : ℝ}
    (hb0 : 0 < b0) (hp0 : 1 < p0) (hCD0 : 0 ≤ C0_D) (hCu0 : 0 ≤ C0_u)
    (hD0 : ∀ s : ℝ, s0 ≤ s → 0 ≤ D s)
    (hDanti : ∀ s1 s2 : ℝ, s0 ≤ s1 → s1 ≤ s2 → D s2 ≤ D s1)
    (hD_init : ∀ᶠ s : ℝ in atTop, D s ≤ C0_D * Real.rpow s (-b0))
    (hu_init : ∀ᶠ s : ℝ in atTop, |u s| ≤ C0_u * Real.rpow s (-p0))
    (h_budget : ∀ {b p C_b C_p B_t : ℝ}, 0 < b → 1 < p → 0 ≤ C_b → 0 ≤ C_p → 0 < B_t →
      (∀ᶠ s : ℝ in atTop, D s ≤ C_b * Real.rpow s (-b)) →
      (∀ᶠ s : ℝ in atTop, |u s| ≤ C_p * Real.rpow s (-p)) →
      ∃ (h s_b C_B C_q B q₀ : ℝ),
        0 < h ∧ 0 < q₀ ∧ q₀ < 1 ∧ 0 ≤ C_B ∧ 0 ≤ C_q ∧ B_t ≤ B ∧ B_t < q₀ / (1 - q₀) ∧
        ∀ s : ℝ, s_b + h ≤ s →
          D s ≤ C_B * Real.rpow s (-B) +
            C_q * Real.rpow (max 0 (D (s - h) - D (s + h))) q₀)
    (h_transfer : ∀ {p C_p C_D3 : ℝ}, 1 < p → 0 ≤ C_p → 0 ≤ C_D3 →
      (∀ᶠ s : ℝ in atTop, |u s| ≤ C_p * Real.rpow s (-p)) →
      (∀ᶠ s : ℝ in atTop, D s ≤ C_D3 * Real.rpow s (-(3 * p))) →
      ∃ C_new : ℝ, 0 ≤ C_new ∧
        ∀ᶠ s : ℝ in atTop, |u s| ≤ C_new * Real.rpow s (-(2 * p - 1 / 2))) :
    ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in atTop,
      |D s| ≤ C * Real.rpow s (-(N : ℝ)) ∧ |u s| ≤ C * Real.rpow s (-(N : ℝ)) := by
  let p_seq : ℕ → ℝ := fun k => Nat.rec p0 (fun _ acc => 2 * acc - 1 / 2) k
  have hp_gt : ∀ k : ℕ, 1 < p_seq k := by
    intro k
    induction k with
    | zero => exact hp0
    | succ k ih => dsimp only [p_seq]; linarith
  have hp_step : ∀ k : ℕ, p_seq k + 1 / 2 ≤ p_seq (k + 1) := by
    intro k
    have h1 := hp_gt k
    dsimp only [p_seq]
    linarith
  have hp_ge_lin : ∀ k : ℕ, p0 + (k : ℝ) / 2 ≤ p_seq k := by
    intro k
    induction k with
    | zero => simp [p_seq]
    | succ k ih =>
        have hk := hp_step k
        push_cast
        linarith
  let b_seq : ℕ → ℝ := fun k => Nat.rec b0 (fun k' _ => 3 * p_seq k') k
  have hb_pos : ∀ k : ℕ, 0 < b_seq k := by
    intro k
    cases k with
    | zero => exact hb0
    | succ k => dsimp only [b_seq]; exact mul_pos (by norm_num) (lt_trans zero_lt_one (hp_gt k))
  have hind : ∀ k : ℕ, ∃ Ck_D Ck_u : ℝ, 0 ≤ Ck_D ∧ 0 ≤ Ck_u ∧
      (∀ᶠ s : ℝ in atTop, D s ≤ Ck_D * Real.rpow s (-(b_seq k))) ∧
      (∀ᶠ s : ℝ in atTop, |u s| ≤ Ck_u * Real.rpow s (-(p_seq k))) := by
    intro k
    induction k with
    | zero => exact ⟨C0_D, C0_u, hCD0, hCu0, hD_init, hu_init⟩
    | succ k ih =>
        obtain ⟨Ck_D, Ck_u, hCDk, hCuk, hDk, huk⟩ := ih
        have h3p : 0 < 3 * p_seq k := mul_pos (by norm_num) (lt_trans zero_lt_one (hp_gt k))
        obtain ⟨h, s_b, C_B, C_q, B, q₀, hh, hq0, hq1, hCB, hCq, hBtB, hBtq, hbud⟩ :=
          h_budget (hb_pos k) (hp_gt k) hCDk hCuk h3p hDk huk
        let s_m : ℝ := max s0 s_b
        have hD0_m : ∀ s : ℝ, s_m ≤ s → 0 ≤ D s := fun s hs => hD0 s (le_trans (le_max_left _ _) hs)
        have hDanti_m : ∀ s1 s2 : ℝ, s_m ≤ s1 → s1 ≤ s2 → D s2 ≤ D s1 :=
          fun s1 s2 h1 h2 => hDanti s1 s2 (le_trans (le_max_left _ _) h1) h2
        have hbud_m : ∀ s : ℝ, s_m + h ≤ s → D s ≤ C_B * Real.rpow s (-B) +
            C_q * Real.rpow (max 0 (D (s - h) - D (s + h))) q₀ :=
          fun s hs => hbud s (by linarith [le_max_right s0 s_b])
        obtain ⟨CD_next, hCD_next, hD_next⟩ := sec08_fast_entropy_bootstrap
          hh hq0 hq1 hCB hCq (lt_of_lt_of_le h3p hBtB)
          hCDk (hb_pos k).le hBtB hBtq hD0_m hDanti_m hbud_m hDk
        obtain ⟨Cu_next, hCu_next, hu_next⟩ :=
          h_transfer (hp_gt k) hCuk hCD_next huk hD_next
        exact ⟨CD_next, Cu_next, hCD_next, hCu_next, hD_next, hu_next⟩
  intro N
  obtain ⟨hCD, Cu, hCD_nn, hCu, hDk, huk⟩ := hind (2 * N + 1)
  have hpk_ge : (N : ℝ) ≤ p_seq (2 * N + 1) := by
    have h1 := hp_ge_lin (2 * N + 1)
    have h2 : ((2 * N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by push_cast; ring
    linarith
  have hbk_ge : (N : ℝ) ≤ b_seq (2 * N + 1) := by
    have h1 := hp_ge_lin (2 * N)
    have h2 : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    dsimp only [b_seq]
    linarith
  refine ⟨max C0_D (max hCD Cu), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max s0 1), hDk, huk] with s hs hDs hus
  have hs0_s : s0 ≤ s := le_trans (le_max_left _ _) hs
  have hs1 : 1 ≤ s := le_trans (le_max_right _ _) hs
  have hD_nn := hD0 s hs0_s
  have h1 : |D s| ≤ hCD * Real.rpow s (-(N : ℝ)) := by
    rw [abs_of_nonneg hD_nn]
    exact le_trans hDs (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)) hCD_nn)
  have h2 : |u s| ≤ Cu * Real.rpow s (-(N : ℝ)) :=
    le_trans hus (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)) hCu)
  have rpow_nn : 0 ≤ Real.rpow s (-(N : ℝ)) := Real.rpow_nonneg (by linarith) _
  exact ⟨le_trans h1 (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
    rpow_nn),
    le_trans h2 (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
      rpow_nn)⟩

/-- Slow-branch derivative approximation `|D'(v) + 1 / (2 v⁴)|` derived unconditionally from
`-D' = 2 I`, slow moment bound `|u(v) - 1/(4v)| ≤ C_u v^{-p}` (`1 < p`), and static `L²`
defect expansion `|I(v) - 64 u(v)⁴| ≤ C_B v^{-(1+r)} + C_q v⁻¹ Δ(v)^q` (`r ≤ 2 + p`). -/
theorem sec08_slow_deriv_D_of_l2_approx {D I u : ℝ → ℝ} {h C_u C_B C_q p r q : ℝ}
    (hp : 1 < p) (_hr3 : 3 < r) (hrp : r ≤ 2 + p)
    (hCu : 0 ≤ C_u) (_hCB : 0 ≤ C_B) (_hCq : 0 ≤ C_q)
    (hD : ∀ᶠ v : ℝ in atTop, HasDerivAt D (-2 * I v) v)
    (hu : ∀ᶠ v : ℝ in atTop, |u v - 1 / (4 * v)| ≤ C_u * Real.rpow v (-p))
    (hI_quad : ∀ᶠ v : ℝ in atTop,
      |I v - 64 * u v ^ 4| ≤
        C_B * Real.rpow v (-(1 + r)) +
          C_q * Real.rpow v (-1) * Real.rpow (max 0 (D (v - h) - D (v + h))) q) :
    ∀ᶠ v : ℝ in atTop, HasDerivAt D (deriv D v) v ∧
      |deriv D v + 1 / (2 * v ^ 4)| ≤
        (2 * C_B + 64 * C_u) * Real.rpow v (-(1 + r)) +
          (2 * C_q) * Real.rpow v (-1) * Real.rpow (max 0 (D (v - h) - D (v + h))) q := by
  have h_rem : Tendsto (fun x : ℝ => C_u * Real.rpow x (-(p - 1))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).const_mul C_u
  obtain ⟨s_rem, hs_rem⟩ := eventually_atTop.1
    (h_rem.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [eventually_ge_atTop (max 1 s_rem), hD, hu, hI_quad] with
    v hv hDv huv hIv
  have hv1 : 1 ≤ v := le_trans (le_max_left _ _) hv
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv1
  have hdv_eq : deriv D v = -2 * I v := hDv.deriv
  have huv_sm : C_u * Real.rpow v (-p) ≤ 1 / (4 * v) := by
    have hm1 : Real.rpow v (-1) = v⁻¹ := Real.rpow_neg_one v
    have hsp : Real.rpow v (-p) = v⁻¹ * Real.rpow v (-(p - 1)) := by
      rw [← hm1, sec08_rpow_add_of_pos hv_pos]; congr 1; ring
    rw [hsp]
    calc C_u * (v⁻¹ * Real.rpow v (-(p - 1)))
        = v⁻¹ * (C_u * Real.rpow v (-(p - 1))) := by ring
      _ ≤ v⁻¹ * (1 / 4) := mul_le_mul_of_nonneg_left (hs_rem v (le_trans (le_max_right _ _) hv))
          (by positivity)
      _ = 1 / (4 * v) := by ring
  have hu_abs : |u v| ≤ 1 / (2 * v) := by
    have hid : u v = (u v - 1 / (4 * v)) + 1 / (4 * v) := by ring
    have htri : |u v| ≤ |u v - 1 / (4 * v)| + |1 / (4 * v)| := by
      calc |u v| = |(u v - 1 / (4 * v)) + 1 / (4 * v)| := congrArg abs hid
        _ ≤ |u v - 1 / (4 * v)| + |1 / (4 * v)| := abs_add_le _ _
    have h4v : |1 / (4 * v)| = 1 / (4 * v) := abs_of_pos (by positivity)
    linarith [htri, huv, huv_sm, h4v, show (1 / (4 * v) : ℝ) + 1 / (4 * v) = 1 / (2 * v) by ring]
  have hv4_abs : |1 / (4 * v)| ≤ 1 / (2 * v) := by
    rw [abs_of_pos (by positivity : 0 < 1 / (4 * v))]
    field_simp [hv_pos.ne']; norm_num
  have hcubic : |u v ^ 3 + u v ^ 2 * (1 / (4 * v)) + u v * (1 / (4 * v)) ^ 2 +
      (1 / (4 * v)) ^ 3| ≤ 1 / (2 * v ^ 3) := by
    have htri : |u v ^ 3 + u v ^ 2 * (1 / (4 * v)) + u v * (1 / (4 * v)) ^ 2 + (1 / (4 * v)) ^ 3| ≤
        |u v| ^ 3 + |u v| ^ 2 * |1 / (4 * v)| + |u v| * |1 / (4 * v)| ^ 2 + |1 / (4 * v)| ^ 3 := by
      have h1 := abs_add_le (u v ^ 3 + u v ^ 2 * (1 / (4 * v)) + u v * (1 / (4 * v)) ^ 2)
        ((1 / (4 * v)) ^ 3)
      have h2 := abs_add_le (u v ^ 3 + u v ^ 2 * (1 / (4 * v))) (u v * (1 / (4 * v)) ^ 2)
      have h3 := abs_add_le (u v ^ 3) (u v ^ 2 * (1 / (4 * v)))
      simp only [abs_pow, abs_mul] at h1 h2 h3
      linarith
    have h12 : (1 / (2 * v)) ^ 3 = 1 / (8 * v ^ 3) := by ring
    have ha3 : |u v| ^ 3 ≤ 1 / (8 * v ^ 3) :=
      (pow_le_pow_left₀ (abs_nonneg _) hu_abs 3).trans_eq h12
    have ha2 : |u v| ^ 2 * |1 / (4 * v)| ≤ 1 / (8 * v ^ 3) := by
      have hm := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu_abs 2) hv4_abs (abs_nonneg _)
        (by positivity)
      exact hm.trans_eq (by ring)
    have ha1 : |u v| * |1 / (4 * v)| ^ 2 ≤ 1 / (8 * v ^ 3) := by
      have hm := mul_le_mul hu_abs (pow_le_pow_left₀ (abs_nonneg _) hv4_abs 2) (by positivity)
        (by positivity)
      exact hm.trans_eq (by ring)
    have ha0 : |1 / (4 * v)| ^ 3 ≤ 1 / (8 * v ^ 3) :=
      (pow_le_pow_left₀ (abs_nonneg _) hv4_abs 3).trans_eq h12
    linarith [htri, ha3, ha2, ha1, ha0, show (4 : ℝ) * (1 / (8 * v ^ 3)) = 1 / (2 * v ^ 3) by ring]
  have h64_bd : |64 * u v ^ 4 - 1 / (4 * v ^ 4)| ≤ 32 * C_u * Real.rpow v (-(1 + r)) := by
    have hfac : 64 * u v ^ 4 - 1 / (4 * v ^ 4) =
        64 * (u v - 1 / (4 * v)) *
          (u v ^ 3 + u v ^ 2 * (1 / (4 * v)) + u v * (1 / (4 * v)) ^ 2 + (1 / (4 * v)) ^ 3) := by
      field_simp [hv_pos.ne']; ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    have hm := mul_le_mul huv hcubic (abs_nonneg _) (mul_nonneg hCu (Real.rpow_nonneg hv_pos.le _))
    have hpow : Real.rpow v (-p) * (1 / (2 * v ^ 3)) = (1 / 2 : ℝ) * Real.rpow v (-(3 + p)) := by
      have hv3 := sec08_rpow_neg3 hv_pos
      calc Real.rpow v (-p) * (1 / (2 * v ^ 3))
          = (1 / 2 : ℝ) * (Real.rpow v (-p) * (v ^ 3)⁻¹) := by ring
        _ = (1 / 2 : ℝ) * (Real.rpow v (-p) * Real.rpow v (-3)) := by rw [← hv3]
        _ = (1 / 2 : ℝ) * Real.rpow v (-(3 + p)) := by
            rw [sec08_rpow_add_of_pos hv_pos]; congr 2; ring
    have hexp : Real.rpow v (-(3 + p)) ≤ Real.rpow v (-(1 + r)) :=
      Real.rpow_le_rpow_of_exponent_le hv1 (by linarith)
    calc 64 * |u v - 1 / (4 * v)| * |u v ^ 3 + u v ^ 2 * (1 / (4 * v)) +
            u v * (1 / (4 * v)) ^ 2 + (1 / (4 * v)) ^ 3|
        = 64 * (|u v - 1 / (4 * v)| * |u v ^ 3 + u v ^ 2 * (1 / (4 * v)) +
            u v * (1 / (4 * v)) ^ 2 + (1 / (4 * v)) ^ 3|) := by ring
      _ ≤ 64 * (C_u * Real.rpow v (-p) * (1 / (2 * v ^ 3))) :=
            mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = 64 * ((1 / 2 : ℝ) * (C_u * Real.rpow v (-(3 + p)))) := by
            rw [mul_assoc C_u, hpow]; ring
      _ = 32 * C_u * Real.rpow v (-(3 + p)) := by ring
      _ ≤ 32 * C_u * Real.rpow v (-(1 + r)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
  refine ⟨by rw [hdv_eq]; exact hDv, ?_⟩
  rw [hdv_eq]
  have hid : -2 * I v + 1 / (2 * v ^ 4) =
      -2 * ((I v - 64 * u v ^ 4) + (64 * u v ^ 4 - 1 / (4 * v ^ 4))) := by ring
  rw [hid, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri : |I v - 64 * u v ^ 4 + (64 * u v ^ 4 - 1 / (4 * v ^ 4))| ≤
      |I v - 64 * u v ^ 4| + |64 * u v ^ 4 - 1 / (4 * v ^ 4)| := abs_add_le _ _
  linarith [hIv, h64_bd]

/-- Slow-branch geometric iteration improving `(p_k, r_k)` toward `(2, 4)`: derives
`∀ ε > 0, |u - 1/(4s)| ≤ Cε s^{-2+ε} ∧ |D - 1/(6s³)| ≤ Cε s^{-4+ε} ∧ |Δ| ≤ Cε s^{-4+ε}`. -/
theorem sec08_slow_iteration_induction {D I u : ℝ → ℝ} {s0 p0 C_D C_u0 : ℝ}
    (h : ℝ) (hh : 0 < h) (hp0 : 1 < p0) (hp0_lt : p0 < 2) (hCD : 0 ≤ C_D) (hCu0 : 0 ≤ C_u0)
    (hD0 : ∀ s : ℝ, s0 ≤ s → 0 ≤ D s)
    (hDanti : ∀ s1 s2 : ℝ, s0 ≤ s1 → s1 ≤ s2 → D s2 ≤ D s1)
    (hD_deriv : ∀ᶠ v : ℝ in atTop, HasDerivAt D (-2 * I v) v)
    (hD3 : ∀ᶠ s : ℝ in atTop, D s ≤ C_D * Real.rpow s (-3))
    (hu_init : ∀ᶠ s : ℝ in atTop, |u s - 1 / (4 * s)| ≤ C_u0 * Real.rpow s (-p0))
    (h_l2_step : ∀ {p C_u : ℝ}, 1 < p → p < 2 → 0 ≤ C_u →
      (∀ᶠ v : ℝ in atTop, |u v - 1 / (4 * v)| ≤ C_u * Real.rpow v (-p)) →
      ∃ C_B C_q q : ℝ, 0 < q ∧ q ≤ 1 ∧ 2 + p < 4 * q ∧ 0 ≤ C_B ∧ 0 ≤ C_q ∧
        ∀ᶠ v : ℝ in atTop, |I v - 64 * u v ^ 4| ≤
          C_B * Real.rpow v (-(1 + (2 + p))) +
            C_q * Real.rpow v (-1) * Real.rpow (max 0 (D (v - h) - D (v + h))) q)
    (h_ric_step : ∀ {p C_D1 C_Δ1 : ℝ}, 1 < p → p < 2 → 0 ≤ C_D1 → 0 ≤ C_Δ1 →
      (∀ᶠ s : ℝ in atTop, |D s - 1 / (6 * s ^ 3)| ≤ C_D1 * Real.rpow s (-(2 + p))) →
      (∀ᶠ s : ℝ in atTop, |D (s - h) - D (s + h)| ≤ C_Δ1 * Real.rpow s (-(2 + p))) →
      Sec08MomentRiccatiInputWith u ((3 * p - 2) / 4))
    (htend_slow : Tendsto (fun s : ℝ => s * u s) atTop (𝓝 (1 / 4))) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε s_out : ℝ, 0 ≤ Cε ∧ ∀ s : ℝ, s_out ≤ s →
      |u s - 1 / (4 * s)| ≤ Cε * Real.rpow s (-2 + ε) ∧
      |D s - 1 / (6 * s ^ 3)| ≤ Cε * Real.rpow s (-4 + ε) ∧
      |D (s - h) - D (s + h)| ≤ Cε * Real.rpow s (-4 + ε) := by
  let p_seq : ℕ → ℝ := fun k => Nat.rec p0 (fun _ acc => (3 * acc + 2) / 4) k
  have hp_band : ∀ k : ℕ, 1 < p_seq k ∧ p_seq k < 2 := by
    intro k
    induction k with
    | zero => exact ⟨hp0, hp0_lt⟩
    | succ k ih => dsimp only [p_seq]; constructor <;> linarith [ih.1, ih.2]
  have hp_err : ∀ k : ℕ, 2 - p_seq k = (3 / 4 : ℝ) ^ k * (2 - p0) := by
    intro k
    induction k with
    | zero => simp [p_seq]
    | succ k ih =>
        dsimp only [p_seq]
        rw [pow_succ']
        linarith
  have step_D_Delta : ∀ {p C_u : ℝ}, 1 < p → p < 2 → 0 ≤ C_u →
      (∀ᶠ v : ℝ in atTop, |u v - 1 / (4 * v)| ≤ C_u * Real.rpow v (-p)) →
      ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
        (∀ᶠ s : ℝ in atTop, |D s - 1 / (6 * s ^ 3)| ≤ C1 * Real.rpow s (-(2 + p))) ∧
        (∀ᶠ s : ℝ in atTop, |D (s - h) - D (s + h)| ≤ C2 * Real.rpow s (-(2 + p))) := by
    intro p C_u hp1 hp2 hCu hu_p
    obtain ⟨C_B, C_q, q, hq0, hq1, hrq, hCB, hCq, hI_quad⟩ := h_l2_step hp1 hp2 hCu hu_p
    have hderiv := sec08_slow_deriv_D_of_l2_approx hp1 (by linarith : 3 < 2 + p) le_rfl
      hCu hCB hCq hD_deriv hu_p hI_quad
    obtain ⟨⟨C1, hC1, hD1⟩, ⟨C2, hC2, hΔ2⟩⟩ := sec08_slow_entropy_bootstrap
      hh hq0 hq1 hCD (by positivity) (by positivity)
      (by linarith : 3 < 2 + p) (by linarith : 2 + p < 4) hrq hD0 hDanti hD3 hderiv
    exact ⟨C1, C2, hC1, hC2, hD1, hΔ2⟩
  have hind : ∀ k : ℕ, ∃ Ck_u Ck_D Ck_Δ : ℝ, 0 ≤ Ck_u ∧ 0 ≤ Ck_D ∧ 0 ≤ Ck_Δ ∧
      (∀ᶠ s : ℝ in atTop, |u s - 1 / (4 * s)| ≤ Ck_u * Real.rpow s (-p_seq k)) ∧
      (∀ᶠ s : ℝ in atTop, |D s - 1 / (6 * s ^ 3)| ≤ Ck_D * Real.rpow s (-(2 + p_seq k))) ∧
      (∀ᶠ s : ℝ in atTop, |D (s - h) - D (s + h)| ≤ Ck_Δ * Real.rpow s (-(2 + p_seq k))) := by
    intro k
    induction k with
    | zero =>
        obtain ⟨C1, C2, hC1, hC2, hD1, hΔ2⟩ := step_D_Delta hp0 hp0_lt hCu0 hu_init
        exact ⟨C_u0, C1, C2, hCu0, hC1, hC2, hu_init, hD1, hΔ2⟩
    | succ k ih =>
        obtain ⟨_, Ck_D, Ck_Δ, _, hCDk, hCΔk, _, hDk, hΔk⟩ := ih
        have hp_k := hp_band k
        have hric_k := h_ric_step hp_k.1 hp_k.2 hCDk hCΔk hDk hΔk
        let δ : ℝ := (3 * p_seq k - 2) / 4
        have hδ0 : 0 < δ := by dsimp only [δ]; linarith [hp_k.1]
        have hδ1 : δ < 1 := by dsimp only [δ]; linarith [hp_k.2]
        obtain ⟨Cu_next, hCu_next, hu_next⟩ :=
          sec08_riccati_slow_rate hric_k htend_slow hδ0 hδ1 le_rfl
        have hu_next' : ∀ᶠ s : ℝ in atTop,
            |u s - 1 / (4 * s)| ≤ Cu_next * Real.rpow s (-p_seq (k + 1)) := by
          have hexp : -(1 + δ) = -p_seq (k + 1) := by dsimp only [δ, p_seq]; ring
          simpa only [hexp] using hu_next
        have hp_next := hp_band (k + 1)
        obtain ⟨CD_next, CΔ_next, hCD_next, hCΔ_next, hD_next, hΔ_next⟩ :=
          step_D_Delta hp_next.1 hp_next.2 hCu_next hu_next'
        exact ⟨Cu_next, CD_next, CΔ_next, hCu_next, hCD_next, hCΔ_next,
          hu_next', hD_next, hΔ_next⟩
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / (2 - p0))
    (by norm_num : (3 / 4 : ℝ) < 1)
  have hp_le_ε : 2 - p_seq k < ε := by
    rw [hp_err k]
    rwa [lt_div_iff₀ (by linarith : 0 < 2 - p0)] at hk
  obtain ⟨Cu, CD, CΔ, hCu, hCDk, hCΔk, huk, hDk, hΔk⟩ := hind k
  let Cε : ℝ := max Cu (max CD CΔ)
  obtain ⟨s1, hs1⟩ := eventually_atTop.1
    (eventually_ge_atTop (1 : ℝ) |>.and (huk.and (hDk.and hΔk)))
  refine ⟨Cε, s1, by positivity, fun s hs => ?_⟩
  obtain ⟨hs1_le, hu_s, hD_s, hΔ_s⟩ := hs1 s hs
  have hrp1 : Real.rpow s (-p_seq k) ≤ Real.rpow s (-2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hs1_le (by linarith)
  have hrp2 : Real.rpow s (-(2 + p_seq k)) ≤ Real.rpow s (-4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hs1_le (by linarith)
  have hCu_le : Cu ≤ Cε := le_max_left _ _
  have hCD_le : CD ≤ Cε := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCΔ_le : CΔ ≤ Cε := le_trans (le_max_right _ _) (le_max_right _ _)
  exact ⟨le_trans hu_s (mul_le_mul hCu_le hrp1 (Real.rpow_nonneg (by linarith) _) (by positivity)),
    le_trans hD_s (mul_le_mul hCD_le hrp2 (Real.rpow_nonneg (by linarith) _) (by positivity)),
    le_trans hΔ_s (mul_le_mul hCΔ_le hrp2 (Real.rpow_nonneg (by linarith) _) (by positivity))⟩

/-- Non-circular upstream PDE/chart/variation inputs from Sections 5–7 and static slice
expansions for `ThmProperDichotomyStatement`. None of the branch conclusions (`s u → 0` vs
`s u → 1/4`, `instant_gradient`, `riccati_base`, `fast_chart_growth`, `fast_riccati_all`,
`slow_deriv_D_step`, `slow_defect_lower`, `D = 1/(6s³) + O(...)`, or `E²/log s → 16`) are
assumed; every one is derived inside `thmProperDichotomy_of_pdeInputs`. -/
structure Sec08DichotomyPDEInputs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ)
    (z : TerminalKernel S K) (G : CylDeckGroup.{u}) (c₁ c₂ : ℝ) : Prop where
  (hk : IsClosedRicciFlowHeatKernel (S := S) (K := K))
  (hdens : HasSmoothDensity (S := S) (K := K) z)
  (htang : HasCylindricalTangentAtAllScales (S := S) (K := K) G z)
  (hc₁ : 2 < c₁)
  (hc₁₂ : c₁ < c₂)
  (hc₂ : c₂ < 3)
  (nonneg_defect : ∀ v : ℝ, 0 ≤ solitonDefect (S := S) (K := K) z v)
  (deriv_D : ∃ s0 : ℝ, ∀ v : ℝ, s0 ≤ v →
    HasDerivAt (properD (S := S) (K := K) G z) (-2 * solitonDefect (S := S) (K := K) z v) v)
  (tendsto_D : Tendsto (properD (S := S) (K := K) G z) atTop (𝓝 0))
  (tendsto_defect : Tendsto (solitonDefect (S := S) (K := K) z) atTop (𝓝 0))
  (proj_and_cubic :
    ∃ (a : ℝ → ℝ) (C_p s0 : ℝ), 0 ≤ C_p ∧ ∀ v : ℝ, s0 ≤ v →
      32 * a v ^ 2 ≤ 4 * Real.sqrt (solitonDefect (S := S) (K := K) z v) +
        C_p * Real.rpow (solitonDefect (S := S) (K := K) z v) (3 / 4 - 1 / 8) ∧
      properD (S := S) (K := K) G z v ≤ (32 / 3 : ℝ) * |a v| ^ 3 +
        C_p * Real.rpow (solitonDefect (S := S) (K := K) z v) (1 - 1 / 8))
  (moment_two_base :
    ∃ (s0 c₁' C_M B_a B_N : ℝ) (u' a N X : ℝ → ℝ),
      1 ≤ s0 ∧ 2 < c₁' ∧ 0 ≤ C_M ∧ 0 ≤ B_a ∧ 0 ≤ B_N ∧ ∀ s : ℝ, s0 ≤ s →
        HasDerivAt (fun t => properUWith (S := S) (K := K) G z t c₁ c₂) (u' s) s ∧
        |a s| ≤ B_a * Real.rpow s (-(3 / 4 - 1 / 64)) ∧
        0 ≤ N s ∧ N s ≤ B_N * Real.rpow s (-(3 / 2 - 1 / 64)) ∧
        0 ≤ X s ∧ X s ≤ B_N * Real.rpow s (-(3 / 2 - 1 / 64)) ∧
        |properUWith (S := S) (K := K) G z s c₁ c₂ - a s| ≤ C_M * Real.rpow s (1 / 64) *
          (a s ^ 2 + N s ^ 2 + Real.rpow s (-c₁')) ∧
        |u' s + 4 * a s ^ 2| ≤ C_M * Real.rpow s (1 / 64) *
          (|a s| ^ 3 + |a s| * N s + N s ^ 2 + X s * (|a s| + N s) +
            X s ^ 2 + X s * Real.rpow s (-c₁' / 2) + Real.rpow s (-1 - c₁')))
  (fast_chart_budget_step :
    ∀ {b p C_b C_p B_t : ℝ}, 0 < b → 1 < p → 0 ≤ C_b → 0 ≤ C_p → 0 < B_t →
      (∀ᶠ s : ℝ in atTop, properD (S := S) (K := K) G z s ≤ C_b * Real.rpow s (-b)) →
      (∀ᶠ s : ℝ in atTop, |properUWith (S := S) (K := K) G z s c₁ c₂| ≤ C_p * Real.rpow s (-p)) →
      ∃ (s_b C_B C_q B q₀ : ℝ),
        0 < q₀ ∧ q₀ < 1 ∧ 0 ≤ C_B ∧ 0 ≤ C_q ∧ B_t ≤ B ∧ B_t < q₀ / (1 - q₀) ∧
        ∀ s : ℝ, s_b + Real.log 2 ≤ s →
          properD (S := S) (K := K) G z s ≤ C_B * Real.rpow s (-B) +
            C_q * Real.rpow (max 0 (properDelta (S := S) (K := K) G z s)) q₀)
  (fast_cutoff_transfer_step :
    ∀ {p C_p C_D3 : ℝ}, 1 < p → 0 ≤ C_p → 0 ≤ C_D3 →
      (∀ᶠ s : ℝ in atTop, |properUWith (S := S) (K := K) G z s c₁ c₂| ≤ C_p * Real.rpow s (-p)) →
      (∀ᶠ s : ℝ in atTop, properD (S := S) (K := K) G z s ≤ C_D3 * Real.rpow s (-(3 * p))) →
      ∃ (u_aux : ℝ → ℝ) (C_tr : ℝ), 0 ≤ C_tr ∧
        Sec08MomentRiccatiInputWith u_aux (2 * p - 3 / 2) ∧
        (∀ᶠ s : ℝ in atTop, |u_aux s| ≤ C_tr * Real.rpow s (-p)) ∧
        (∀ᶠ s : ℝ in atTop,
          |properUWith (S := S) (K := K) G z s c₁ c₂| ≤
            C_tr * (|u_aux s| + Real.rpow s (-(2 * p - 1 / 2)))))
  (entropy_radius : ThmProperEntropyRadiusStatement (S := S) (K := K))
  (bdd_chartRadius :
    ∀ j : ℕ, j < 5 → ∀ᶠ s : ℝ in atTop,
      BddAbove {r : ℝ | 0 ≤ r ∧
        Nonempty (Sec07CylChart (I := I) (N := M) (H := H) G
          (rescaledSliceMetric (S := S) (T := T) (Real.exp (-s)))
          (rescaledSlicePotential (S := S) (K := K) z (Real.exp (-s))) j r)})
  (slow_variation :
    ∃ (P e_cut : ℝ → ℝ) (S_max C_e ε₀ : ℝ),
      0 < S_max ∧ 0 ≤ C_e ∧ 0 < ε₀ ∧ ε₀ < 1 / 2 ∧
      ∀ᶠ v : ℝ in atTop,
        8 * deriv (fun t => properUWith (S := S) (K := K) G z t c₁ c₂) v = P v + e_cut v ∧
        |P v| ≤ Real.sqrt (S_max * solitonDefect (S := S) (K := K) z v) ∧
        |e_cut v| ≤ C_e * (Real.sqrt (solitonDefect (S := S) (K := K) z v) *
          Real.rpow v (-1 + ε₀) + Real.rpow v (-3 + ε₀)))
  (slow_l2_defect_step :
    ∀ {p C_u : ℝ}, 1 < p → p < 2 → 0 ≤ C_u →
      (∀ᶠ v : ℝ in atTop,
        |properUWith (S := S) (K := K) G z v c₁ c₂ - 1 / (4 * v)| ≤ C_u * Real.rpow v (-p)) →
      ∃ C_B C_q q : ℝ, 0 < q ∧ q ≤ 1 ∧ 2 + p < 4 * q ∧ 0 ≤ C_B ∧ 0 ≤ C_q ∧
        ∀ᶠ v : ℝ in atTop,
          |solitonDefect (S := S) (K := K) z v -
              64 * properUWith (S := S) (K := K) G z v c₁ c₂ ^ 4| ≤
            C_B * Real.rpow v (-(1 + (2 + p))) +
              C_q * Real.rpow v (-1) * Real.rpow (max 0 (properDelta (S := S) (K := K) G z v)) q)
  (slow_riccati_improve :
    ∀ {p C_D1 C_Δ1 : ℝ}, 1 < p → p < 2 → 0 ≤ C_D1 → 0 ≤ C_Δ1 →
      (∀ᶠ s : ℝ in atTop,
        |properD (S := S) (K := K) G z s - 1 / (6 * s ^ 3)| ≤ C_D1 * Real.rpow s (-(2 + p))) →
      (∀ᶠ s : ℝ in atTop,
        |properDelta (S := S) (K := K) G z s| ≤ C_Δ1 * Real.rpow s (-(2 + p))) →
      Sec08MomentRiccatiInputWith (fun s => properUWith (S := S) (K := K) G z s c₁ c₂)
        ((3 * p - 2) / 4))

/-- Non-circular derivation of `ThmProperDichotomyStatement` from `Sec08DichotomyPDEInputs`:
derives `instant_gradient`, the Riccati dichotomy, the fast polynomial/super-polynomial decay and
chart-radius growth `A_j(e^{-s}) / √(log s) → ∞`, and slow asymptotics
`u = 1/(4s) + O(s^{-2+ε})`, `D = 1/(6s³) + O(s^{-4+ε})`, `Δ = O(s^{-4+ε})`, `E² / log s → 16`. -/
theorem thmProperDichotomy_of_pdeInputs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    (hPDE : ∀ (c₁ c₂ : ℝ), 2 < c₁ → c₁ < c₂ → c₂ < 3 →
      ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}),
        IsClosedRicciFlowHeatKernel (S := S) (K := K) →
        HasSmoothDensity (S := S) (K := K) z →
        HasCylindricalTangentAtAllScales (S := S) (K := K) G z →
        Sec08DichotomyPDEInputs S K z G c₁ c₂) :
    ThmProperDichotomyStatement (I := I) (M := M) (T := T) (hT := hT) (S := S) (K := K) := by
  intro c₁ c₂ hc₁ hc₁₂ hc₂ z G hk hdens htang
  let hpde := hPDE c₁ c₂ hc₁ hc₁₂ hc₂ z G hk hdens htang
  let D : ℝ → ℝ := properD (S := S) (K := K) G z
  let u : ℝ → ℝ := fun s => properUWith (S := S) (K := K) G z s c₁ c₂
  let I_fn : ℝ → ℝ := solitonDefect (S := S) (K := K) z
  obtain ⟨s0_d, hD_deriv⟩ := hpde.deriv_D
  obtain ⟨s_i1, hs_i1⟩ := eventually_atTop.1
    (hpde.tendsto_defect.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨a_proj, C_p, s0_p, hCp, hproj⟩ := hpde.proj_and_cubic
  let C_inst : ℝ := C_p + 16 * Real.sqrt (1 / 8 + C_p / 32) * (C_p / 32)
  have hC_inst_nn : 0 ≤ C_inst := by dsimp only [C_inst]; positivity
  let s0_inst : ℝ := max (max s0_d (max s0_p s_i1)) 1
  obtain ⟨C_D, s_D, hCD_nn, hsD_ge, h_ode⟩ :=
    sec08_sharp_instant_gradient_ode (s0 := s0_inst) (C0 := C_inst) (δ := 1 / 8)
      (le_max_right _ _) hC_inst_nn (by norm_num) (by norm_num)
      (fun v hv => hD_deriv v (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hv))
      (fun v _ => hpde.nonneg_defect v) hpde.tendsto_D
      (fun v hv => by
        have hv_p : s0_p ≤ v := le_trans (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _))) hv
        have hv_1 : s_i1 ≤ v := le_trans (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_left _ _))) hv
        exact sec08_instant_gradient_of_projection_bound (by norm_num) (by norm_num) hCp
          (hpde.nonneg_defect v) (hs_i1 v hv_1) (hproj v hv_p).1 (hproj v hv_p).2)
  have hD_na := sec08_nonneg_antitone_of_deriv_nonpos_tendsto (D := D) (I := I_fn) (s0 := s0_d)
    hD_deriv (fun w _ => hpde.nonneg_defect w) hpde.tendsto_D
  have hD_anti : ∀ s1 s2 : ℝ, s0_d ≤ s1 → s1 ≤ s2 → D s2 ≤ D s1 := hD_na.1
  have hD_nonneg : ∀ v : ℝ, s0_d ≤ v → 0 ≤ D v := hD_na.2
  have hD3 : ∀ᶠ s : ℝ in atTop, D s ≤ (1 / 6 + C_D) * Real.rpow s (-3) := by
    refine eventually_atTop.2 ⟨max s_D 1, fun s hs => ?_⟩
    have hsD : s_D ≤ s := le_trans (le_max_left _ _) hs
    have hs1 : 1 ≤ s := le_trans (le_max_right _ _) hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have h1 := (h_ode s hsD).1
    have h16 : 1 / (6 * s ^ 3) = (1 / 6 : ℝ) * Real.rpow s (-3) := by
      rw [sec08_rpow_neg3 hs_pos]; field_simp [hs_pos.ne']
    have hrp : Real.rpow s (-4 + 4 * (1 / 8 : ℝ)) ≤ Real.rpow s (-3) :=
      Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
    rw [h16] at h1
    linarith [mul_le_mul_of_nonneg_left hrp hCD_nn]
  obtain ⟨s0_m, c₁', C_M, B_a, B_N, u', a_m, N_m, X_m,
    hs0_m, hc₁', hCM_nn, hBa_nn, hBN_nn, hm_bd⟩ := hpde.moment_two_base
  have hric_base : Sec08MomentRiccatiInputWith u (1 / 8) :=
    sec08_riccati_of_momentTwoEstimates (α_a := 3 / 4 - 1 / 64) (α_N := 3 / 2 - 1 / 64)
      (α_X := 3 / 2 - 1 / 64) (γ := 1 / 8) (η₀ := 1 / 64)
      hs0_m hc₁' (by norm_num) (by norm_num) hCM_nn hBa_nn hBN_nn hBN_nn
      (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num, by linarith⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) (by linarith) (by norm_num) (by linarith) hm_bd
  rcases sec08_riccati_trichotomy (sec08MomentRiccatiInput_of_with hric_base) with
    h_fast | h_slow
  · right
    obtain ⟨C_u0, hCu0, hu_init⟩ := sec08_riccati_fast_rate hric_base h_fast
    have hD_poly := sec08_fast_iteration_induction (D := D) (u := u) (s0 := max s0_d 1)
      (b0 := 3) (p0 := 9 / 8) (C0_D := 1 / 6 + C_D) (C0_u := C_u0)
      (by norm_num) (by norm_num) (by positivity) hCu0
      (fun s hs => hD_nonneg s (le_trans (le_max_left _ _) hs))
      (fun s1 s2 h1 h2 => hD_anti s1 s2 (le_trans (le_max_left _ _) h1) h2)
      hD3
      (by filter_upwards [hu_init] with s hs; refine hs.trans_eq ?_; norm_num)
      (fun {b p C_b C_p B_t} hb hp hCb hCp hBt hDb hup => by
        obtain ⟨s_b, C_B, C_q, B, q₀, hq0, hq1, hCB, hCq, hBtB, hBtq, hbud⟩ :=
          hpde.fast_chart_budget_step hb hp hCb hCp hBt hDb hup
        exact ⟨Real.log 2, s_b, C_B, C_q, B, q₀, Real.log_pos (by norm_num),
          hq0, hq1, hCB, hCq, hBtB, hBtq, hbud⟩)
      (fun {p C_p C_D3} hp hCp hCD3 hup hD3p => by
        obtain ⟨u_aux, C_tr, hCtr, hric_aux, hu_aux_bd, hu_tr⟩ :=
          hpde.fast_cutoff_transfer_step hp hCp hCD3 hup hD3p
        have h_aux_tend : Tendsto (fun s : ℝ => s * u_aux s) atTop (𝓝 0) := by
          have h0 : Tendsto (fun s : ℝ => C_tr * Real.rpow s (-(p - 1))) atTop (𝓝 0) := by
            simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).const_mul C_tr
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
            (by simpa only [neg_zero] using h0.neg) h0 ?_ ?_
          · filter_upwards [hu_aux_bd, eventually_ge_atTop (1 : ℝ)] with s hs h1
            have hs_pos : 0 < s := by linarith
            have h11 : s * |u_aux s| ≤ C_tr * Real.rpow s (-(p - 1)) := by
              have hsp : s * Real.rpow s (-p) = Real.rpow s (-(p - 1)) := by
                calc s * Real.rpow s (-p)
                    = Real.rpow s 1 * Real.rpow s (-p) := by
                        rw [show Real.rpow s 1 = s from Real.rpow_one s]
                  _ = Real.rpow s (1 + -p) := sec08_rpow_add_of_pos hs_pos
                  _ = Real.rpow s (-(p - 1)) := by congr 1; ring
              calc s * |u_aux s| ≤ s * (C_tr * Real.rpow s (-p)) :=
                    mul_le_mul_of_nonneg_left hs hs_pos.le
                _ = C_tr * Real.rpow s (-(p - 1)) := by rw [← hsp]; ring
            nth_rw 1 [← abs_of_pos hs_pos] at h11
            rw [← abs_mul] at h11
            exact (abs_le.mp h11).1
          · filter_upwards [hu_aux_bd, eventually_ge_atTop (1 : ℝ)] with s hs h1
            have hs_pos : 0 < s := by linarith
            have h11 : s * |u_aux s| ≤ C_tr * Real.rpow s (-(p - 1)) := by
              have hsp : s * Real.rpow s (-p) = Real.rpow s (-(p - 1)) := by
                calc s * Real.rpow s (-p)
                    = Real.rpow s 1 * Real.rpow s (-p) := by
                        rw [show Real.rpow s 1 = s from Real.rpow_one s]
                  _ = Real.rpow s (1 + -p) := sec08_rpow_add_of_pos hs_pos
                  _ = Real.rpow s (-(p - 1)) := by congr 1; ring
              calc s * |u_aux s| ≤ s * (C_tr * Real.rpow s (-p)) :=
                    mul_le_mul_of_nonneg_left hs hs_pos.le
                _ = C_tr * Real.rpow s (-(p - 1)) := by rw [← hsp]; ring
            nth_rw 1 [← abs_of_pos hs_pos] at h11
            rw [← abs_mul] at h11
            exact (abs_le.mp h11).2
        obtain ⟨C_r, hCr, hu_r⟩ := sec08_riccati_fast_rate hric_aux h_aux_tend
        have h_exp : -(1 + (2 * p - 3 / 2)) = -(2 * p - 1 / 2) := by ring
        rw [h_exp] at hu_r
        refine ⟨C_tr * (C_r + 1), by positivity, ?_⟩
        filter_upwards [hu_r, hu_tr] with s hrs htrs
        have h1 : |u_aux s| + Real.rpow s (-(2 * p - 1 / 2)) ≤
            (C_r + 1) * Real.rpow s (-(2 * p - 1 / 2)) := by linarith
        exact le_trans htrs ((mul_le_mul_of_nonneg_left h1 hCtr).trans_eq (by ring)))
    refine ⟨hD_poly, sec08_fast_chart_growth_of_entropy_decay G z hk hdens htang
      hpde.entropy_radius hpde.bdd_chartRadius ?_⟩
    intro N
    obtain ⟨C_N, hCN, hDN⟩ := hD_poly N
    refine ⟨C_N, hCN, ?_⟩
    filter_upwards [hDN, eventually_ge_atTop s0_d] with s hs hs0
    have hnn := hD_nonneg s hs0
    exact ⟨hnn, le_trans (le_abs_self _) hs.1⟩
  · left
    let δ0 : ℝ := 1 / 16
    obtain ⟨C_u0, hCu0, hu_init⟩ := sec08_riccati_slow_rate hric_base h_slow
      (by norm_num : (0 : ℝ) < δ0) (by norm_num : δ0 < 1) (by norm_num : δ0 ≤ 1 / 8)
    have hu_init' : ∀ᶠ s : ℝ in atTop,
        |u s - 1 / (4 * s)| ≤ C_u0 * Real.rpow s (-(1 + δ0)) := hu_init
    have hslow_rates := sec08_slow_iteration_induction (D := D) (I := I_fn) (u := u)
      (s0 := max s0_d 1) (p0 := 1 + δ0) (C_D := 1 / 6 + C_D) (C_u0 := C_u0)
      (h := Real.log 2) (Real.log_pos (by norm_num))
      (by dsimp only [δ0]; norm_num) (by dsimp only [δ0]; norm_num)
      (by positivity) hCu0
      (fun s hs => hD_nonneg s (le_trans (le_max_left _ _) hs))
      (fun s1 s2 h1 h2 => hD_anti s1 s2 (le_trans (le_max_left _ _) h1) h2)
      (eventually_atTop.2 ⟨s0_d, fun v hv => hD_deriv v hv⟩)
      hD3 hu_init'
      (fun {p C_u} hp1 hp2 hCu hu_p => hpde.slow_l2_defect_step hp1 hp2 hCu hu_p)
      (fun {p C_D1 C_Δ1} hp1 hp2 hCD1 hCΔ1 hDp hΔp =>
        hpde.slow_riccati_improve hp1 hp2 hCD1 hCΔ1 hDp hΔp)
      h_slow
    refine ⟨fun ε hε => ?_, ?_⟩
    · obtain ⟨Cε, s_out, hCε, hs_out⟩ := hslow_rates ε hε
      exact ⟨Cε, hCε, s_out, hs_out⟩
    obtain ⟨P_v, e_cut, S_max, C_e, ε₀, hSmax, hCe, hε₀0, hε₀2, hs_var⟩ := hpde.slow_variation
    obtain ⟨cI, hcI, hI_lo⟩ := sec08_slow_defect_lower_of_variation hric_base h_slow
      hSmax hCe hε₀0 hε₀2 (by
        filter_upwards [eventually_ge_atTop s0_d, hs_var] with v _ hv
        exact ⟨hpde.nonneg_defect v, hv.1, hv.2.1, hv.2.2⟩)
    have hΔ_lo := sec08_slow_delta_lower_of_defect_lower (h := Real.log 2)
      (Real.log_pos (by norm_num)) hcI (by
        filter_upwards [eventually_ge_atTop s0_d, hI_lo] with v hv hIv
        exact ⟨hD_deriv v hv, hIv⟩)
    exact sec08_slow_E_sq_div_log
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.log_pos (by norm_num))) hcI)
      hΔ_lo (fun ε hε => by
        obtain ⟨Cε, s_out, hCε, h_ev⟩ := hslow_rates ε hε
        refine ⟨Cε, hCε, eventually_atTop.2 ⟨s_out, fun s hs => ?_⟩⟩
        exact le_trans (le_abs_self _) (h_ev s hs).2.2)

end GenericTypeI
