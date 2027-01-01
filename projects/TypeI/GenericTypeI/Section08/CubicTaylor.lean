module

public import GenericTypeI.Statements.Section08
public import DGExt.Analysis.Gaussian.Hermite
public import DifferentialGeometry.Geometry.Measure.ProductFubini
public import DifferentialGeometry.Geometry.Measure.RoundCylinderVolume
public import DifferentialGeometry.Geometry.Measure.ProductMetric
public import DifferentialGeometry.Geometry.Measure.ExponentialWarpedEnd
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
public import DifferentialGeometry.Geometry.Operator.RoughLaplacian.FamilyRegularity
public import DifferentialGeometry.Geometry.Operator.Cylinder
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ModelCoverRoundThreeCylinder
public import DifferentialGeometry.Analysis.Integration.Measure.ExponentialTail

/-!
# Section 8: cubic Taylor and static cylinder projection

This file is a partial audit of `lem:cubic-taylor` and
`lem:static-cylinder-projection` of `generic-type-i.tex` (lines 3805--3899 and
3976--4081) against their Lean statements in
`GenericTypeI/Statements/Section08.lean`.  It proves the one-dimensional
Gaussian/Hermite moments, the axial model moments of `H = x² - 2`, and the
total mass of the antipodal cover model.  It does not prove the two headline
statements, their remainder bounds, or the exact geometric coefficients.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u

abbrev Sec08Sphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local instance sec08SphereMeasurable : MeasurableSpace Sec08Sphere :=
  DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
local instance sec08SphereBorel : BorelSpace Sec08Sphere := ⟨rfl⟩
local instance sec08CylMeasurable : MeasurableSpace Sec07CylModel :=
  DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
local instance sec08CylBorel : BorelSpace Sec07CylModel := ⟨rfl⟩

open DifferentialGeometry.Analysis.Gaussian

/-! ## Integrability of polynomials for the variance-two Gaussian -/

/-- Every polynomial is integrable for the variance-two Gaussian measure. -/
lemma integrable_polynomial_rfGaussian (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x) rfGaussianMeasure := by
  rw [rfGaussianMeasure_eq_withDensity,
    integrable_withDensity_iff_integrable_smul'
      (measurable_rfGaussianDensity.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h := PolynomialGrowth.integrable_mul_rfGaussianDensity (PolynomialGrowth.eval p)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (rfGaussianDensity_nonneg x)]
  ring

lemma integrable_rfHermite (k : ℕ) :
    Integrable (fun x : ℝ => (rfHermite k).eval x) rfGaussianMeasure :=
  integrable_polynomial_rfGaussian (rfHermite k)

lemma integrable_pow_rfGaussian (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) rfGaussianMeasure := by
  simpa using integrable_polynomial_rfGaussian (Polynomial.X ^ n)

lemma integral_rfGaussian_one : (∫ _x : ℝ, (1 : ℝ) ∂rfGaussianMeasure) = 1 := by
  simp

lemma rfHermite_six :
    rfHermite 6 = (Polynomial.X : Polynomial ℝ) ^ 6 -
      Polynomial.C (30 : ℝ) * Polynomial.X ^ 4 +
        Polynomial.C (180 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (120 : ℝ) := by
  apply Polynomial.funext
  intro x
  simp [rfHermite_add_two]
  ring

/-- The second moment of the variance-two Gaussian. -/
lemma integral_rfGaussian_sq : (∫ x : ℝ, x ^ 2 ∂rfGaussianMeasure) = 2 := by
  have h : (fun x : ℝ => x ^ 2) = fun x => (rfHermite 2).eval x + 2 := by
    funext x
    rw [rfHermite_two]
    simp
  calc
    (∫ x : ℝ, x ^ 2 ∂rfGaussianMeasure) =
        ∫ x, ((rfHermite 2).eval x + 2) ∂rfGaussianMeasure := by rw [h]
    _ = (∫ x, (rfHermite 2).eval x ∂rfGaussianMeasure) +
          ∫ x, (2 : ℝ) ∂rfGaussianMeasure :=
      integral_add (integrable_rfHermite 2) (integrable_const 2)
    _ = 0 + 2 := by
      rw [integral_rfHermite_eq_zero_of_pos (by norm_num : 0 < 2), integral_const]
      simp
    _ = 2 := by norm_num

/-- The fourth moment of the variance-two Gaussian. -/
lemma integral_rfGaussian_four : (∫ x : ℝ, x ^ 4 ∂rfGaussianMeasure) = 12 := by
  have h : (fun x : ℝ => x ^ 4) =
      fun x => (rfHermite 4).eval x + 12 * (rfHermite 2).eval x + 12 := by
    funext x
    rw [rfHermite_four, rfHermite_two]
    simp
    ring
  have hA : Integrable (fun x : ℝ => (rfHermite 4).eval x) rfGaussianMeasure :=
    integrable_rfHermite 4
  have hB : Integrable (fun x : ℝ => 12 * (rfHermite 2).eval x) rfGaussianMeasure :=
    (integrable_rfHermite 2).const_mul 12
  have hAB : (∫ x, ((rfHermite 4).eval x + 12 * (rfHermite 2).eval x)
      ∂rfGaussianMeasure) =
      (∫ x, (rfHermite 4).eval x ∂rfGaussianMeasure) +
        ∫ x, 12 * (rfHermite 2).eval x ∂rfGaussianMeasure := by
    simpa only [Pi.add_apply] using integral_add hA hB
  calc
    (∫ x : ℝ, x ^ 4 ∂rfGaussianMeasure) =
        ∫ x, ((rfHermite 4).eval x + 12 * (rfHermite 2).eval x + 12)
          ∂rfGaussianMeasure := by rw [h]
    _ = (∫ x, ((rfHermite 4).eval x + 12 * (rfHermite 2).eval x)
          ∂rfGaussianMeasure) + ∫ x, (12 : ℝ) ∂rfGaussianMeasure :=
      integral_add (hA.add hB) (integrable_const 12)
    _ = ((∫ x, (rfHermite 4).eval x ∂rfGaussianMeasure) +
          ∫ x, 12 * (rfHermite 2).eval x ∂rfGaussianMeasure) +
            ∫ x, (12 : ℝ) ∂rfGaussianMeasure := by
      rw [hAB]
    _ = 12 := by
      rw [integral_rfHermite_eq_zero_of_pos (by norm_num : 0 < 4),
        integral_const_mul, integral_rfHermite_eq_zero_of_pos (by norm_num : 0 < 2),
        integral_const]
      norm_num

/-- The sixth moment of the variance-two Gaussian. -/
lemma integral_rfGaussian_six : (∫ x : ℝ, x ^ 6 ∂rfGaussianMeasure) = 120 := by
  have h : (fun x : ℝ => x ^ 6) =
      fun x => (rfHermite 6).eval x + 30 * (rfHermite 4).eval x +
        180 * (rfHermite 2).eval x + 120 := by
    funext x
    rw [rfHermite_six, rfHermite_four, rfHermite_two]
    simp
    ring
  have hA : Integrable (fun x : ℝ => (rfHermite 6).eval x) rfGaussianMeasure :=
    integrable_rfHermite 6
  have hB : Integrable (fun x : ℝ => 30 * (rfHermite 4).eval x) rfGaussianMeasure :=
    (integrable_rfHermite 4).const_mul 30
  have hC : Integrable (fun x : ℝ => 180 * (rfHermite 2).eval x) rfGaussianMeasure :=
    (integrable_rfHermite 2).const_mul 180
  have hAB : (∫ x, ((rfHermite 6).eval x + 30 * (rfHermite 4).eval x)
      ∂rfGaussianMeasure) =
      (∫ x, (rfHermite 6).eval x ∂rfGaussianMeasure) +
        ∫ x, 30 * (rfHermite 4).eval x ∂rfGaussianMeasure := by
    simpa only [Pi.add_apply] using integral_add hA hB
  have hABC : (∫ x, ((rfHermite 6).eval x + 30 * (rfHermite 4).eval x +
      180 * (rfHermite 2).eval x) ∂rfGaussianMeasure) =
      (∫ x, ((rfHermite 6).eval x + 30 * (rfHermite 4).eval x)
        ∂rfGaussianMeasure) + ∫ x, 180 * (rfHermite 2).eval x ∂rfGaussianMeasure := by
    simpa only [Pi.add_apply] using integral_add (hA.add hB) hC
  calc
    (∫ x : ℝ, x ^ 6 ∂rfGaussianMeasure) =
        ∫ x, ((rfHermite 6).eval x + 30 * (rfHermite 4).eval x +
          180 * (rfHermite 2).eval x + 120) ∂rfGaussianMeasure := by rw [h]
    _ = (∫ x, ((rfHermite 6).eval x + 30 * (rfHermite 4).eval x +
          180 * (rfHermite 2).eval x) ∂rfGaussianMeasure) +
          ∫ x, (120 : ℝ) ∂rfGaussianMeasure :=
      integral_add ((hA.add hB).add hC) (integrable_const 120)
    _ = ((∫ x, ((rfHermite 6).eval x + 30 * (rfHermite 4).eval x)
          ∂rfGaussianMeasure) + ∫ x, 180 * (rfHermite 2).eval x
            ∂rfGaussianMeasure) + ∫ x, (120 : ℝ) ∂rfGaussianMeasure := by
      rw [hABC]
    _ = (((∫ x, (rfHermite 6).eval x ∂rfGaussianMeasure) +
          ∫ x, 30 * (rfHermite 4).eval x ∂rfGaussianMeasure) +
            ∫ x, 180 * (rfHermite 2).eval x ∂rfGaussianMeasure) +
              ∫ x, (120 : ℝ) ∂rfGaussianMeasure := by
      rw [hAB]
    _ = 120 := by
      rw [integral_rfHermite_eq_zero_of_pos (by norm_num : 0 < 6),
        integral_const_mul, integral_rfHermite_eq_zero_of_pos (by norm_num : 0 < 4),
        integral_const_mul, integral_rfHermite_eq_zero_of_pos (by norm_num : 0 < 2),
        integral_const]
      norm_num


/-! ## Exact moments of the quadratic mode `H = x² - 2` -/

/-- The axial profile of the quadratic mode `H = x² - 2`. -/
def sec08H (x : ℝ) : ℝ := x ^ 2 - 2

/-- The auxiliary axial polynomial `4x²` (not claimed to be a gradient norm). -/
def sec08AxialSquare (x : ℝ) : ℝ := 4 * x ^ 2

lemma modelH_eq_sec08H (p : Sec07CylModel) : modelH p = sec08H p.2 := rfl

lemma sec08H_eq_hermite (x : ℝ) : sec08H x = (rfHermite 2).eval x := by
  rw [rfHermite_two]
  simp [sec08H]

lemma integrable_sec08H : Integrable sec08H rfGaussianMeasure := by
  rw [show sec08H = fun x => (rfHermite 2).eval x from funext sec08H_eq_hermite]
  exact integrable_rfHermite 2

lemma integrable_sec08AxialSquare : Integrable sec08AxialSquare rfGaussianMeasure := by
  unfold sec08AxialSquare
  exact (integrable_pow_rfGaussian 2).const_mul 4

lemma integral_sec08H : (∫ x : ℝ, sec08H x ∂rfGaussianMeasure) = 0 := by
  rw [show sec08H = fun x => (rfHermite 2).eval x from funext sec08H_eq_hermite]
  exact integral_rfHermite_eq_zero_of_pos (by norm_num : 0 < 2)

lemma integral_sec08H_sq : (∫ x : ℝ, sec08H x ^ 2 ∂rfGaussianMeasure) = 8 := by
  have h : (fun x : ℝ => sec08H x ^ 2) =
      fun x => (rfHermite 2).eval x * (rfHermite 2).eval x := by
    funext x
    rw [sec08H_eq_hermite]
    ring
  rw [h, integral_rfHermite_mul_rfGaussian 2 2]
  norm_num

lemma integral_sec08H_cube : (∫ x : ℝ, sec08H x ^ 3 ∂rfGaussianMeasure) = 64 := by
  have h : (fun x : ℝ => sec08H x ^ 3) =
      fun x => x ^ 6 - 6 * x ^ 4 + 12 * x ^ 2 - 8 := by
    funext x
    unfold sec08H
    ring
  rw [h]
  have h6 : Integrable (fun x : ℝ => x ^ 6) rfGaussianMeasure :=
    integrable_pow_rfGaussian 6
  have h4 : Integrable (fun x : ℝ => 6 * x ^ 4) rfGaussianMeasure :=
    (integrable_pow_rfGaussian 4).const_mul 6
  have h2 : Integrable (fun x : ℝ => 12 * x ^ 2) rfGaussianMeasure :=
    (integrable_pow_rfGaussian 2).const_mul 12
  calc
    (∫ x : ℝ, (x ^ 6 - 6 * x ^ 4 + 12 * x ^ 2 - 8) ∂rfGaussianMeasure) =
        (∫ x : ℝ, (x ^ 6 - 6 * x ^ 4 + 12 * x ^ 2) ∂rfGaussianMeasure) -
          ∫ x : ℝ, (8 : ℝ) ∂rfGaussianMeasure :=
      integral_sub ((h6.sub h4).add h2) (integrable_const 8)
    _ = ((∫ x : ℝ, (x ^ 6 - 6 * x ^ 4) ∂rfGaussianMeasure) +
          ∫ x : ℝ, 12 * x ^ 2 ∂rfGaussianMeasure) -
            ∫ x : ℝ, (8 : ℝ) ∂rfGaussianMeasure := by
      rw [show (∫ x : ℝ, (x ^ 6 - 6 * x ^ 4 + 12 * x ^ 2) ∂rfGaussianMeasure) =
          (∫ x : ℝ, (x ^ 6 - 6 * x ^ 4) ∂rfGaussianMeasure) +
            ∫ x : ℝ, 12 * x ^ 2 ∂rfGaussianMeasure from
        integral_add (h6.sub h4) h2]
    _ = (((∫ x : ℝ, x ^ 6 ∂rfGaussianMeasure) -
          ∫ x : ℝ, 6 * x ^ 4 ∂rfGaussianMeasure) +
            ∫ x : ℝ, 12 * x ^ 2 ∂rfGaussianMeasure) -
              ∫ x : ℝ, (8 : ℝ) ∂rfGaussianMeasure := by
      rw [show (∫ x : ℝ, (x ^ 6 - 6 * x ^ 4) ∂rfGaussianMeasure) =
          (∫ x : ℝ, x ^ 6 ∂rfGaussianMeasure) -
            ∫ x : ℝ, 6 * x ^ 4 ∂rfGaussianMeasure from integral_sub h6 h4]
    _ = 64 := by
      rw [integral_rfGaussian_six, integral_const_mul, integral_rfGaussian_four,
        integral_const_mul, integral_rfGaussian_sq, integral_const]
      norm_num

lemma integral_sec08H_mul_sq : (∫ x : ℝ, x ^ 2 * sec08H x ∂rfGaussianMeasure) = 8 := by
  have h : (fun x : ℝ => x ^ 2 * sec08H x) = fun x => x ^ 4 - 2 * x ^ 2 := by
    funext x
    unfold sec08H
    ring
  rw [h]
  have h4 : Integrable (fun x : ℝ => x ^ 4) rfGaussianMeasure :=
    integrable_pow_rfGaussian 4
  have h2 : Integrable (fun x : ℝ => 2 * x ^ 2) rfGaussianMeasure :=
    (integrable_pow_rfGaussian 2).const_mul 2
  calc
    (∫ x : ℝ, (x ^ 4 - 2 * x ^ 2) ∂rfGaussianMeasure) =
        (∫ x : ℝ, x ^ 4 ∂rfGaussianMeasure) -
          ∫ x : ℝ, 2 * x ^ 2 ∂rfGaussianMeasure := integral_sub h4 h2
    _ = 8 := by
      rw [integral_rfGaussian_four, integral_const_mul, integral_rfGaussian_sq]
      norm_num

lemma integral_sec08AxialSquare : (∫ x : ℝ, sec08AxialSquare x ∂rfGaussianMeasure) = 8 := by
  unfold sec08AxialSquare
  rw [integral_const_mul, integral_rfGaussian_sq]
  norm_num

lemma integral_sec08H_mul_axialSquare :
    (∫ x : ℝ, sec08H x * sec08AxialSquare x ∂rfGaussianMeasure) = 32 := by
  have h : (fun x : ℝ => sec08H x * sec08AxialSquare x) =
      fun x => 4 * x ^ 4 - 8 * x ^ 2 := by
    funext x
    unfold sec08H sec08AxialSquare
    ring
  rw [h]
  have h4 : Integrable (fun x : ℝ => 4 * x ^ 4) rfGaussianMeasure :=
    (integrable_pow_rfGaussian 4).const_mul 4
  have h2 : Integrable (fun x : ℝ => 8 * x ^ 2) rfGaussianMeasure :=
    (integrable_pow_rfGaussian 2).const_mul 8
  calc
    (∫ x : ℝ, (4 * x ^ 4 - 8 * x ^ 2) ∂rfGaussianMeasure) =
        (∫ x : ℝ, 4 * x ^ 4 ∂rfGaussianMeasure) -
          ∫ x : ℝ, 8 * x ^ 2 ∂rfGaussianMeasure := integral_sub h4 h2
    _ = 32 := by
      rw [integral_const_mul, integral_rfGaussian_four, integral_const_mul,
        integral_rfGaussian_sq]
      norm_num

lemma x_sq_density_integral : (∫ y : ℝ, y ^ 2 * rfGaussianDensity y ∂(volume : Measure ℝ)) = 2 := by
  rw [← integral_rfGaussian_eq_integral_density (fun y : ℝ => y ^ 2)]
  exact integral_rfGaussian_sq

lemma integral_cylMeasure_axial_nonneg (f : ℝ → ℝ) (hfm : Measurable f)
    (hf0 : ∀ y, 0 ≤ f y)
    (hf : Integrable (fun y : ℝ => f y * rfGaussianDensity y) (volume : Measure ℝ)) :
    (∫ p, f p.2 ∂cylMeasure) = ∫ x : ℝ, f x ∂rfGaussianMeasure := by
  have hmsnd : Measurable (fun p : Sec07CylModel => p.2) :=
    continuous_snd.measurable
  have hmeas : Measurable (fun p : Sec07CylModel => f p.2) :=
    hfm.comp hmsnd
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun p : Sec07CylModel => f p.2)
    (Filter.Eventually.of_forall fun p => hf0 p.2) hmeas.aestronglyMeasurable]
  rw [cylMeasure]
  have hdens : Measurable (fun p : Sec07CylModel => ENNReal.ofReal (cylDensity p)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold cylDensity
    fun_prop
  have hg : Measurable (fun p : Sec07CylModel => ENNReal.ofReal (f p.2)) :=
    hmeas.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens hg]
  have hlin : (∫⁻ p : Sec07CylModel,
      ENNReal.ofReal (cylDensity p) * ENNReal.ofReal (f p.2)
        ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          (I := CylModelI) (M := Sec07CylModel) cylMetric) =
      ENNReal.ofReal (∫ x : ℝ, f x ∂rfGaussianMeasure) := by
    have hprod : ∀ p : Sec07CylModel,
        ENNReal.ofReal (cylDensity p) * ENNReal.ofReal (f p.2) =
        ENNReal.ofReal (f p.2 * ((8 * Real.pi)⁻¹ * rfGaussianDensity p.2)) := by
      intro p
      rw [← ENNReal.ofReal_mul (cylDensity_pos p).le]
      congr 1
      unfold cylDensity rfGaussianDensity
      ring_nf
    simp_rw [hprod]
    rw [show (fun p : Sec07CylModel =>
        ENNReal.ofReal (f p.2 * ((8 * Real.pi)⁻¹ * rfGaussianDensity p.2))) =
        fun p => ENNReal.ofReal ((8 * Real.pi)⁻¹) *
          ENNReal.ofReal (f p.2 * rfGaussianDensity p.2) by
      funext p
      rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (8 * Real.pi)⁻¹)]
      congr 1
      ring]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [cylMetric, DifferentialGeometry.Geometry.roundThreeCylinderShrinkerMetric]
    have hprodint :=
      DifferentialGeometry.Geometry.lintegral_riemannianVolumeMeasure_prod_real
        (h := DifferentialGeometry.Geometry.roundTwoSphereShrinkerMetric)
        (A := fun _ : Sec08Sphere => (1 : ℝ≥0∞))
        (B := fun y : ℝ => ENNReal.ofReal (f y * rfGaussianDensity y))
        measurable_const (by
          exact (hfm.mul measurable_rfGaussianDensity).ennreal_ofReal)
    have hprodint' : (∫⁻ a : Sec07CylModel,
        ENNReal.ofReal (f a.2 * rfGaussianDensity a.2)
          ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
            (I := CylModelI) (M := Sec07CylModel)
            (DifferentialGeometry.Geometry.roundTwoSphereShrinkerMetric.prod
              (euclideanMetric (E := ℝ)))) =
        (∫⁻ x : Sec08Sphere, (1 : ℝ≥0∞)
          ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
            (I := 𝓡 2) (M := Sec08Sphere)
            DifferentialGeometry.Geometry.roundTwoSphereShrinkerMetric) *
          ∫⁻ y : ℝ, ENNReal.ofReal (f y * rfGaussianDensity y) ∂(volume : Measure ℝ) := by
      simpa only [CylModelI, Sec07CylModel, Sec08Sphere, one_mul, cylMetric,
        DifferentialGeometry.Geometry.roundThreeCylinderShrinkerMetric] using hprodint
    rw [hprodint']
    rw [lintegral_one]
    rw [DifferentialGeometry.Geometry.riemannianVolumeMeasure_roundTwoSphereShrinkerMetric_univ_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hf
      (Filter.Eventually.of_forall fun y => mul_nonneg (hf0 y) (rfGaussianDensity_nonneg y))]
    rw [ENNReal.ofReal_inv_of_pos (by positivity : (0:ℝ) < 8 * Real.pi)]
    rw [← mul_assoc]
    rw [show (ENNReal.ofReal (8 * Real.pi))⁻¹ * ENNReal.ofReal (8 * Real.pi) = 1 from
      ENNReal.inv_mul_cancel
        (ENNReal.ofReal_pos.mpr (by positivity : (0:ℝ) < 8 * Real.pi)).ne'
        ENNReal.ofReal_ne_top]
    rw [one_mul]
    rw [integral_rfGaussian_eq_integral_density f]
  change (∫⁻ p : Sec07CylModel,
    ENNReal.ofReal (cylDensity p) * ENNReal.ofReal (f p.2)
      ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := CylModelI) (M := Sec07CylModel) cylMetric).toReal =
    ∫ x : ℝ, f x ∂rfGaussianMeasure
  rw [hlin]
  rw [ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => hf0 x


/-! ## Cylinder moments against `cylMeasure` -/

lemma integral_cylMeasure_one : (∫ _p : Sec07CylModel, (1 : ℝ) ∂cylMeasure) = 1 := by
  simpa using integral_cylMeasure_axial_nonneg (fun _ : ℝ => (1 : ℝ)) measurable_const
    (fun _ => zero_le_one)
    (by simpa only [one_mul] using
      PolynomialGrowth.integrable_mul_rfGaussianDensity (PolynomialGrowth.const (1 : ℝ)))

lemma integral_cylMeasure_x_sq : (∫ p : Sec07CylModel, p.2 ^ 2 ∂cylMeasure) = 2 := by
  simpa [integral_rfGaussian_sq] using
    integral_cylMeasure_axial_nonneg (fun y : ℝ => y ^ 2) (measurable_id.pow_const 2)
      (fun _ => sq_nonneg _)
      (PolynomialGrowth.integrable_mul_rfGaussianDensity
        (PolynomialGrowth.id.pow 2))

lemma integral_cylMeasure_x_four : (∫ p : Sec07CylModel, p.2 ^ 4 ∂cylMeasure) = 12 := by
  simpa [integral_rfGaussian_four] using
    integral_cylMeasure_axial_nonneg (fun y : ℝ => y ^ 4) (measurable_id.pow_const 4)
      (fun _ => by positivity)
      (PolynomialGrowth.integrable_mul_rfGaussianDensity
        (PolynomialGrowth.id.pow 4))

lemma integral_cylMeasure_x_six : (∫ p : Sec07CylModel, p.2 ^ 6 ∂cylMeasure) = 120 := by
  simpa [integral_rfGaussian_six] using
    integral_cylMeasure_axial_nonneg (fun y : ℝ => y ^ 6) (measurable_id.pow_const 6)
      (fun _ => by positivity)
      (PolynomialGrowth.integrable_mul_rfGaussianDensity
        (PolynomialGrowth.id.pow 6))

lemma integrable_cylMeasure_x_sq :
    Integrable (fun p : Sec07CylModel => p.2 ^ 2) cylMeasure := by
  have hmsnd : Measurable (fun p : Sec07CylModel => p.2) :=
    continuous_snd.measurable
  have hmeas : Measurable (fun p : Sec07CylModel => p.2 ^ 2) :=
    hmsnd.pow_const 2
  have h := integral_cylMeasure_x_sq
  rw [integral_eq_lintegral_of_nonneg_ae
    (f := fun p : Sec07CylModel => p.2 ^ 2)
    (Filter.Eventually.of_forall fun p => sq_nonneg (p.2 : ℝ))
    hmeas.aestronglyMeasurable] at h
  have hne : (∫⁻ p : Sec07CylModel, ENNReal.ofReal (p.2 ^ 2) ∂cylMeasure) ≠ ⊤ := by
    intro htop
    rw [htop] at h
    simp at h
  have hL : (∫⁻ p : Sec07CylModel, ENNReal.ofReal (p.2 ^ 2) ∂cylMeasure) =
      ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_toReal hne, h]
  have hInt := integrable_toReal_of_lintegral_ne_top hmeas.ennreal_ofReal.aemeasurable
    (by rw [hL]; exact ENNReal.ofReal_ne_top)
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hInt

instance sec08CylMeasure_finite : IsFiniteMeasure cylMeasure := by
  constructor
  have hreal : cylMeasure.real Set.univ = 1 := by
    have h := integral_cylMeasure_one
    rw [integral_const] at h
    simpa using h
  by_contra h
  rw [not_lt_top_iff] at h
  rw [Measure.real_def, h] at hreal
  simp at hreal

lemma integral_cylMeasure_modelH : (∫ p : Sec07CylModel, modelH p ∂cylMeasure) = 0 := by
  have hx2 : Integrable (fun p : Sec07CylModel => p.2 ^ 2) cylMeasure :=
    integrable_cylMeasure_x_sq
  calc
    (∫ p : Sec07CylModel, modelH p ∂cylMeasure) =
        ∫ p : Sec07CylModel, p.2 ^ 2 - 2 ∂cylMeasure := by
      apply integral_congr_ae
      filter_upwards with p
      simp [modelH]
    _ = (∫ p : Sec07CylModel, p.2 ^ 2 ∂cylMeasure) - ∫ p : Sec07CylModel, (2 : ℝ) ∂cylMeasure :=
      integral_sub' hx2 (integrable_const 2)
    _ = 2 - 2 := by
      rw [integral_cylMeasure_x_sq]
      rw [show (∫ p : Sec07CylModel, (2 : ℝ) ∂cylMeasure) =
          2 * ∫ p : Sec07CylModel, (1 : ℝ) ∂cylMeasure by
        rw [← integral_const_mul]
        congr 1
        funext p
        ring]
      rw [integral_cylMeasure_one]
      norm_num
    _ = 0 := by norm_num

lemma integral_cylMeasure_modelH_sq : (∫ p : Sec07CylModel, modelH p ^ 2 ∂cylMeasure) = 8 := by
  have hf0 : ∀ y : ℝ, 0 ≤ (y ^ 2 - 2) ^ 2 := fun y => sq_nonneg (y ^ 2 - 2)
  have hfm : Measurable (fun y : ℝ => (y ^ 2 - 2) ^ 2) := by
    exact ((measurable_id.pow_const 2).sub measurable_const).pow_const 2
  have hf : Integrable (fun y : ℝ => (y ^ 2 - 2) ^ 2 * rfGaussianDensity y)
      (volume : Measure ℝ) := by
    have hbase : PolynomialGrowth (fun y : ℝ => y ^ 2 + (-2 : ℝ)) :=
      (PolynomialGrowth.id.pow 2).add (PolynomialGrowth.const (-2))
    have hpg : PolynomialGrowth (fun y : ℝ => (y ^ 2 + (-2 : ℝ)) ^ 2) :=
      hbase.pow 2
    have hInt := PolynomialGrowth.integrable_mul_rfGaussianDensity hpg
    convert hInt using 1
  have h := integral_cylMeasure_axial_nonneg (fun y : ℝ => (y ^ 2 - 2) ^ 2) hfm hf0 hf
  have h1 : (∫ x : ℝ, (x ^ 2 - 2) ^ 2 ∂rfGaussianMeasure) = 8 := by
    simpa [sec08H] using integral_sec08H_sq
  exact h.trans h1

lemma integrable_cylMeasure_of_nonneg_integral (f : ℝ → ℝ) (hfm : Measurable f)
    (hf0 : ∀ y : ℝ, 0 ≤ f y)
    (_hf : Integrable (fun y : ℝ => f y * rfGaussianDensity y) (volume : Measure ℝ))
    {c : ℝ} (hc : 0 < c)
    (h : (∫ p : Sec07CylModel, f p.2 ∂cylMeasure) = c) :
    Integrable (fun p : Sec07CylModel => f p.2) cylMeasure := by
  have hmsnd : Measurable (fun p : Sec07CylModel => p.2) :=
    continuous_snd.measurable
  have hmeas : Measurable (fun p : Sec07CylModel => f p.2) := hfm.comp hmsnd
  have h2 := h
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun p : Sec07CylModel => f p.2)
    (Filter.Eventually.of_forall fun p => hf0 p.2) hmeas.aestronglyMeasurable] at h2
  have hne : (∫⁻ p : Sec07CylModel, ENNReal.ofReal (f p.2) ∂cylMeasure) ≠ ⊤ := by
    intro htop
    rw [htop] at h2
    simp at h2
    linarith
  have hL : (∫⁻ p : Sec07CylModel, ENNReal.ofReal (f p.2) ∂cylMeasure) =
      ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal hne, h2]
  have hInt := integrable_toReal_of_lintegral_ne_top hmeas.ennreal_ofReal.aemeasurable
    (by rw [hL]; exact ENNReal.ofReal_ne_top)
  simpa only [ENNReal.toReal_ofReal (hf0 _)] using hInt

lemma integrable_cylMeasure_x_four :
    Integrable (fun p : Sec07CylModel => p.2 ^ 4) cylMeasure :=
  integrable_cylMeasure_of_nonneg_integral (fun y : ℝ => y ^ 4)
    (measurable_id.pow_const 4) (fun _ => by positivity)
    (PolynomialGrowth.integrable_mul_rfGaussianDensity (PolynomialGrowth.id.pow 4))
    (by norm_num) integral_cylMeasure_x_four

lemma integrable_cylMeasure_x_six :
    Integrable (fun p : Sec07CylModel => p.2 ^ 6) cylMeasure :=
  integrable_cylMeasure_of_nonneg_integral (fun y : ℝ => y ^ 6)
    (measurable_id.pow_const 6) (fun _ => by positivity)
    (PolynomialGrowth.integrable_mul_rfGaussianDensity (PolynomialGrowth.id.pow 6))
    (by norm_num) integral_cylMeasure_x_six

lemma integral_cylMeasure_x_sq_mul_modelH :
    (∫ p : Sec07CylModel, p.2 ^ 2 * modelH p ∂cylMeasure) = 8 := by
  have hx4 : Integrable (fun p : Sec07CylModel => p.2 ^ 4) cylMeasure :=
    integrable_cylMeasure_x_four
  have hx2 : Integrable (fun p : Sec07CylModel => 2 * p.2 ^ 2) cylMeasure :=
    (integrable_cylMeasure_x_sq).const_mul 2
  calc
    (∫ p : Sec07CylModel, p.2 ^ 2 * modelH p ∂cylMeasure) =
        ∫ p : Sec07CylModel, p.2 ^ 4 - 2 * p.2 ^ 2 ∂cylMeasure := by
      apply integral_congr_ae
      filter_upwards with p
      simp [modelH]
      ring
    _ = (∫ p : Sec07CylModel, p.2 ^ 4 ∂cylMeasure) -
          ∫ p : Sec07CylModel, 2 * p.2 ^ 2 ∂cylMeasure :=
      integral_sub' hx4 hx2
    _ = 12 - 2 * 2 := by
      rw [integral_cylMeasure_x_four, integral_const_mul, integral_cylMeasure_x_sq]
    _ = 8 := by norm_num

/-! ## The weighted measure at the antipodal model -/

lemma perelmanDensity_cylPotential_zero (p : Sec07CylModel) :
    perelmanDensity 3 1 (cylPotential 0) p = 2 * cylDensity p := by
  unfold perelmanDensity perelmanDensityPrefactor cylDensity cylPotential
  have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
  rw [show (4 * Real.pi * 1) = 4 * Real.pi by ring]
  have hexp : (-(↑(3:ℕ) : ℝ) / 2) = (-(1 : ℝ) / 2) + (-1) := by norm_num
  rw [hexp]
  have h := Real.rpow_add h4 (-(1 : ℝ) / 2) (-1)
  rw [show (4 * Real.pi).rpow (-(1 : ℝ) / 2 + -1) =
      (4 * Real.pi).rpow (-(1 : ℝ) / 2) * (4 * Real.pi).rpow (-1) from h]
  rw [show (4 * Real.pi).rpow (-1) = (4 * Real.pi)⁻¹ by
    simpa only [Real.rpow_eq_pow] using Real.rpow_neg_one (4 * Real.pi)]
  field_simp
  norm_num
  ring

lemma perelmanWeightedMeasure_cylPotential_zero :
    perelmanWeightedMeasure
        (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          (I := CylModelI) (M := Sec07CylModel) cylMetric) 3 1 (cylPotential 0) =
      ENNReal.ofReal 2 • cylMeasure := by
  rw [perelmanWeightedMeasure, cylMeasure]
  have hdens : (fun p : Sec07CylModel =>
      ENNReal.ofReal (perelmanDensity 3 1 (cylPotential 0) p)) =
      fun p => (ENNReal.ofReal 2) • ENNReal.ofReal (cylDensity p) := by
    funext p
    rw [perelmanDensity_cylPotential_zero p, ENNReal.ofReal_mul (by norm_num)]
    rfl
  rw [hdens]
  have hf : Measurable (fun p : Sec07CylModel => ENNReal.ofReal (cylDensity p)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold cylDensity
    fun_prop
  change (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
      (I := CylModelI) (M := Sec07CylModel) cylMetric).withDensity
        ((ENNReal.ofReal 2) • fun p => ENNReal.ofReal (cylDensity p)) =
    ENNReal.ofReal 2 • (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
      (I := CylModelI) (M := Sec07CylModel) cylMetric).withDensity
        (fun p => ENNReal.ofReal (cylDensity p))
  rw [withDensity_smul _ hf]

lemma normGradSqFun_cylPotential_zero (p : Sec07CylModel) :
    normGradSqFun (I := CylModelI) (M := Sec07CylModel) cylMetric (cylPotential 0) p =
      p.2 ^ 2 / 4 := by
  have hfun : cylPotential 0 = fun q : Sec07CylModel => (fun y : ℝ => y ^ 2 / 4) q.2 := by
    funext q
    simp [cylPotential]
  rw [hfun]
  have h := DifferentialGeometry.Geometry.Operator.inner_gradFun_comp_height_cylinderMetric
    (g := DifferentialGeometry.Geometry.roundTwoSphereShrinkerMetric)
    (f := fun y : ℝ => y ^ 2 / 4) (by fun_prop) p
  have hderiv : deriv (fun y : ℝ => y ^ 2 / 4) p.2 = p.2 / 2 := by
    simp
    ring
  have hline : DifferentialGeometry.Geometry.Metric.lineMetric =
      euclideanMetric (E := ℝ) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rfl
  rw [DifferentialGeometry.Geometry.Metric.cylinderMetric] at h
  rw [hline] at h
  have h' : normGradSqFun (I := CylModelI) (M := Sec07CylModel) cylMetric
      (fun q : Sec07CylModel => q.2 ^ 2 / 4) p = (p.2 / 2) ^ 2 := by
    simpa [normGradSqFun_def, hderiv, cylMetric,
      DifferentialGeometry.Geometry.roundThreeCylinderShrinkerMetric,
      DifferentialGeometry.Geometry.Metric.cylinderMetric] using h
  rw [h']
  ring

lemma metricScalarAt_cylMetric (p : Sec07CylModel) :
    metricScalarAt (I := CylModelI) (M := Sec07CylModel) cylMetric p = 1 :=
  DifferentialGeometry.Geometry.roundThreeCylinderShrinkerMetric_scalarCurvature p

/-! ## The model mass of the antipodal cover -/

/-- The normalized shrinker mass of the potential `x²/4` on the round cylinder is `2`. -/
lemma normalizedShrinkerMass_cylPotential_zero :
    normalizedShrinkerMass
      (I := CylModelI) (M := Sec07CylModel) cylMetric (cylPotential 0) = ENNReal.ofReal 2 := by
  have hfun : cylPotential 0 =
      fun p : Sec07CylModel =>
        DifferentialGeometry.Geometry.roundThreeCylinderShrinkerPotential p + (-1) := by
    funext p
    rw [cylPotential_apply,
      DifferentialGeometry.Geometry.roundThreeCylinderShrinkerPotential_apply]
    ring
  rw [hfun, cylMetric]
  rw [normalizedShrinkerMass_add_const]
  rw [DifferentialGeometry.Geometry.normalizedShrinkerMass_roundThreeCylinderShrinker]
  rw [show ENNReal.ofReal (Real.exp (-(-1 : ℝ))) =
      ENNReal.ofReal (Real.exp 1) by ring_nf]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg 1)]
  congr 1
  have he : Real.exp (1 : ℝ) * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith

/-- The real total mass and the normalized shrinker mass agree. -/
lemma ofReal_modelMass_eq_normalizedShrinkerMass
    (G : SmoothRiemannianMetric CylModelI Sec07CylModel) (F : Sec07CylModel → ℝ)
    (hF : Integrable (fun p => Real.exp (-(F p)))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := CylModelI) (M := Sec07CylModel) G)) :
    ENNReal.ofReal (modelMass G F) =
      normalizedShrinkerMass
        (I := CylModelI) (M := Sec07CylModel) G F := by
  unfold modelMass
  rw [normalizedShrinkerMass_eq_const_mul_lintegral]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  rw [hdim]
  rw [show (4 * Real.pi) ^ (-(↑(3:ℕ) : ℝ) / 2) =
      (4 * Real.pi) ^ (-(3 / 2 : ℝ)) by congr 1; norm_num]
  have hInt := ofReal_integral_eq_lintegral_ofReal hF
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  rw [← hInt]
  convert ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (4 * Real.pi) ^ (-(3:ℝ) / 2))
    using 2 <;> norm_num

/-- Integrability of the Gaussian weight `e^{-x²/4}` on the round cylinder. -/
lemma integrable_exp_neg_cylPotential_zero :
    Integrable (fun p : Sec07CylModel => Real.exp (-(cylPotential 0 p)))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := CylModelI) (M := Sec07CylModel) cylMetric) := by
  have hmass := normalizedShrinkerMass_cylPotential_zero
  rw [normalizedShrinkerMass_eq_const_mul_lintegral] at hmass
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  rw [hdim] at hmass
  set c : ℝ := (4 * Real.pi) ^ (-(↑(3:ℕ) : ℝ) / 2) with hcdef
  change ENNReal.ofReal c *
      (∫⁻ p : Sec07CylModel, ENNReal.ofReal (Real.exp (-(cylPotential 0 p)))
        ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          (I := CylModelI) (M := Sec07CylModel) cylMetric) = ENNReal.ofReal 2 at hmass
  have hc0 : ENNReal.ofReal c ≠ 0 := by
    apply (ENNReal.ofReal_pos.mpr ?_).ne'
    rw [hcdef]
    positivity
  have hcinf : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmass' : ENNReal.ofReal c *
      (∫⁻ p : Sec07CylModel, ENNReal.ofReal (Real.exp (-(cylPotential 0 p)))
        ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          (I := CylModelI) (M := Sec07CylModel) cylMetric) =
      ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * ENNReal.ofReal 2) := by
    rw [hmass, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hcinf, one_mul]
  have hL : (∫⁻ p : Sec07CylModel,
      ENNReal.ofReal (Real.exp (-(cylPotential 0 p)))
        ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          (I := CylModelI) (M := Sec07CylModel) cylMetric) =
      (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal 2 :=
    (ENNReal.mul_right_inj hc0 hcinf).mp hmass'
  have hne : (∫⁻ p : Sec07CylModel,
      ENNReal.ofReal (Real.exp (-(cylPotential 0 p)))
        ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          (I := CylModelI) (M := Sec07CylModel) cylMetric) ≠ ⊤ := by
    rw [hL]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc0) ENNReal.ofReal_ne_top
  have hcont : Continuous
      (fun p : Sec07CylModel => Real.exp (-(cylPotential 0 p))) := by
    apply Real.continuous_exp.comp
    unfold cylPotential
    apply Continuous.neg
    apply Continuous.add continuous_const
    exact (continuous_snd.pow 2).div_const 4
  have hmeasReal : @Measurable Sec07CylModel ℝ
      DifferentialGeometry.Integral.Measure.Invariance.instMeasurableSpace_differentialGeometry_1
      Real.measurableSpace (fun p : Sec07CylModel => Real.exp (-(cylPotential 0 p))) :=
    hcont.measurable
  have hmeas : AEMeasurable
      (fun p : Sec07CylModel => ENNReal.ofReal (Real.exp (-(cylPotential 0 p))))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := CylModelI) (M := Sec07CylModel) cylMetric) := by
    have hmeasENN : Measurable
        (fun p : Sec07CylModel => ENNReal.ofReal (Real.exp (-(cylPotential 0 p)))) :=
      hmeasReal.ennreal_ofReal
    exact hmeasENN.aemeasurable (μ :=
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := CylModelI) (M := Sec07CylModel) cylMetric)
  have hInt := integrable_toReal_of_lintegral_ne_top hmeas hne
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using hInt

/-- The total mass of the antipodal cover model `(cylMetric, x²/4)` is `2`. -/
lemma modelMass_cylPotential_zero :
    modelMass cylMetric (cylPotential 0) = 2 := by
  have hrel := ofReal_modelMass_eq_normalizedShrinkerMass cylMetric (cylPotential 0)
    integrable_exp_neg_cylPotential_zero
  rw [normalizedShrinkerMass_cylPotential_zero] at hrel
  have hnn : 0 ≤ modelMass cylMetric (cylPotential 0) := by
    unfold modelMass
    have hint : 0 ≤ ∫ p : Sec07CylModel, Real.exp (-(cylPotential 0 p))
        ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
          (I := CylModelI) (M := Sec07CylModel) cylMetric :=
      integral_nonneg fun p => (Real.exp_pos _).le
    positivity
  exact (ENNReal.ofReal_eq_ofReal_iff hnn (by norm_num)).mp hrel

/-! ## The antipodal-quotient normalization defect -/

/-- The antipodal deck group has `c = log 2 - log 2 = 0`. -/
lemma sec08Antipodal_c : CylDeckGroup.antipodal.c = 0 := by
  unfold CylDeckGroup.c
  have h2 : Nat.card CylDeckGroup.antipodal.Γ = 2 := by
    rcases CylDeckGroup.antipodal.kind_card with h | h
    · exact absurd h.1 (by simp [CylDeckGroup.antipodal])
    · exact h.2
  rw [h2]
  simp

lemma sec08Antipodal_theta : CylDeckGroup.antipodal.theta = -1 := by
  unfold CylDeckGroup.theta
  rw [sec08Antipodal_c]
  norm_num

/-- The `a = 0` slice of `LemCubicTaylorStatement` forces the exact identity
`Θ - W + (Θ-1)(V-1) = 0` on every model pair with `N = 0`.  This is the shape in which
the antipodal-quotient normalization defect appears. -/
lemma modelW_cylPotential_zero : modelW cylMetric (cylPotential 0) = -2 := by
  unfold modelW
  rw [DifferentialGeometry.RicciFlow.bamlerWFunctional_eq_bamler_integral]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  rw [hdim, perelmanWeightedMeasure_cylPotential_zero, integral_smul_measure]
  norm_num
  have hx2 : Integrable (fun p : Sec07CylModel => p.2 ^ 2 / 2) cylMeasure :=
    (integrable_cylMeasure_x_sq).div_const 2
  have h1 : (∫ p : Sec07CylModel, p.2 ^ 2 / 2 - 2 ∂cylMeasure) = -1 := by
    calc
      (∫ p : Sec07CylModel, p.2 ^ 2 / 2 - 2 ∂cylMeasure) =
          (∫ p : Sec07CylModel, p.2 ^ 2 / 2 ∂cylMeasure) -
            ∫ p : Sec07CylModel, (2 : ℝ) ∂cylMeasure :=
        integral_sub' hx2 (integrable_const 2)
      _ = (1 / 2) * 2 - 2 := by
        rw [show (∫ p : Sec07CylModel, p.2 ^ 2 / 2 ∂cylMeasure) =
            (1 / 2) * ∫ p : Sec07CylModel, p.2 ^ 2 ∂cylMeasure by
          rw [← integral_const_mul]
          congr 1
          funext p
          ring]
        rw [integral_cylMeasure_x_sq]
        rw [show (∫ p : Sec07CylModel, (2 : ℝ) ∂cylMeasure) =
            2 * ∫ p : Sec07CylModel, (1 : ℝ) ∂cylMeasure by
          rw [← integral_const_mul]
          congr 1
          funext p
          ring]
        rw [integral_cylMeasure_one]
        norm_num
      _ = -1 := by norm_num
  convert congrArg (fun x : ℝ => 2 * x) h1 using 1
  · congr 1
    apply integral_congr_ae
    filter_upwards with p
    change cylMetric.inner p
      (gradFun (I := CylModelI) cylMetric (cylPotential 0) p)
      (gradFun (I := CylModelI) cylMetric (cylPotential 0) p) +
      metricScalarAt (I := CylModelI) (M := Sec07CylModel) cylMetric p +
      p.2 ^ 2 / 4 - 3 = p.2 ^ 2 / 2 - 2
    rw [← normGradSqFun_def, normGradSqFun_cylPotential_zero p, metricScalarAt_cylMetric p]
    ring
  · norm_num

theorem cubicTaylor_at_zero
    (h : LemCubicTaylorStatement.{u})
    (Gq : CylDeckGroup.{u}) (G : SmoothRiemannianMetric CylModelI Sec07CylModel)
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
  have hzero :
      |Gq.theta - modelWQuot Gq G F + (Gq.theta - 1) * (modelMassQuot Gq G F - 1)| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    simpa using hmain
  exact abs_eq_zero.mp hzero

/-- Triage regression (replaying `x-h5`'s counterexample): on the unperturbed antipodal model
`(cylMetric, cylPotential 0)`, the OLD unnormalized cover expression evaluates to `-1` (Lean
translation defect: integrating over the 2-sheeted cover without dividing by `|Γ| = 2`), whereas
the REPAIRED quotient-normalized expression `modelWQuot` / `modelMassQuot` evaluates to `0`,
matching `paper/generic-type-i.tex`, lines 3770--3773 and 3805--3824. -/
theorem sec08_antipodal_normalization_triage :
    (CylDeckGroup.antipodal.theta - modelW cylMetric (cylPotential 0) +
      (CylDeckGroup.antipodal.theta - 1) * (modelMass cylMetric (cylPotential 0) - 1) = -1) ∧
    (CylDeckGroup.antipodal.theta - modelWQuot CylDeckGroup.antipodal cylMetric (cylPotential 0) +
      (CylDeckGroup.antipodal.theta - 1) *
        (modelMassQuot CylDeckGroup.antipodal cylMetric (cylPotential 0) - 1) = 0) := by
  have hcard : (Nat.card CylDeckGroup.antipodal.Γ : ℝ) = 2 := by
    rcases CylDeckGroup.antipodal.kind_card with ⟨hk, _⟩ | ⟨_, hc⟩
    · cases hk
    · exact_mod_cast hc
  have htheta : CylDeckGroup.antipodal.theta = -1 := by
    unfold CylDeckGroup.theta CylDeckGroup.c
    rw [hcard]
    norm_num
  constructor
  · rw [htheta, modelW_cylPotential_zero, modelMass_cylPotential_zero]
    norm_num
  · unfold modelWQuot modelMassQuot
    rw [htheta, hcard, modelW_cylPotential_zero, modelMass_cylPotential_zero]
    norm_num

end GenericTypeI
end
end
