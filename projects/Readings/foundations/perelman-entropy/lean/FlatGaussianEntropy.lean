/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Functional
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.PDE
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic

/-! # Perelman's entropy for flat Gaussian test densities of arbitrary width -/
noncomputable section
namespace RicciFlow.Entropy.FlatGaussian
open MeasureTheory ProbabilityTheory DifferentialGeometry.Analysis.Parabolic.Euclidean
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped BigOperators RealInnerProductSpace NNReal Laplacian

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- One-dimensional density of heat at positive time s, whose variance is 2s. -/
def heatFactor (s x : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-(x ^ 2) / (4 * s))

private lemma heatFactor_eq_pdf {s : ℝ} (hs : 0 < s) : heatFactor s =
    gaussianPDFReal 0 (2*s).toNNReal := by
  funext x
  simp only [heatFactor, gaussianPDFReal, sub_zero, Real.coe_toNNReal _ (by positivity : 0 ≤ 2*s)]
  rw [show 2 * Real.pi * (2*s) = 4 * Real.pi * s by ring, show 2 * (2*s) = 4*s by ring]

theorem heatFactor_mass {s : ℝ} (hs : 0 < s) : ∫ x, heatFactor s x = 1 := by
  rw [heatFactor_eq_pdf hs]
  exact integral_gaussianPDFReal_eq_one _ ((Real.toNNReal_pos.mpr (by positivity : 0 < 2*s)).ne')

theorem heatFactor_second_moment {s : ℝ} (hs : 0 < s) :
    ∫ x, heatFactor s x * x ^ 2 = 2 * s := by
  let v := (2*s).toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simp only [sub_zero] at h
  rw [integral_gaussianReal_eq_integral_smul hv] at h
  simpa only [v, heatFactor_eq_pdf hs, smul_eq_mul,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2*s)] using h

/-- Write the n-dimensional heat kernel as the product of its one-dimensional factors. -/
def heatDensity {n : ℕ} (s : ℝ) (x : Space n) : ℝ := ∏ i, heatFactor s (x i)

-- BEGIN READER heatDensity_mass
theorem heatDensity_mass {s : ℝ} (hs : 0 < s) (n : ℕ) : ∫ x : Space n, heatDensity s x = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  change (∫ x : Fin n → ℝ, ∏ i, heatFactor s (x i)) = _
  rw [integral_fintype_prod_volume_eq_prod]
  simp [heatFactor_mass hs]
-- END READER heatDensity_mass

private theorem coordinate_second_moment {s : ℝ} (hs : 0 < s) {n : ℕ} (i : Fin n) :
    ∫ x : Space n, heatDensity s x * x i ^ 2 = 2*s := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  change (∫ x : Fin n → ℝ, (∏ j, heatFactor s (x j)) * x i^2) = _
  let F (j : Fin n) (x : ℝ) := heatFactor s x * (if j = i then x^2 else 1)
  have hF (x : Fin n → ℝ) : (∏ j, F j (x j)) = (∏ j, heatFactor s (x j)) * x i^2 := by
    simp only [F, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  simp_rw [← hF]
  rw [integral_fintype_prod_volume_eq_prod]
  have hI (j : Fin n) : ∫ x, F j x = (if j = i then 2*s else 1) := by
    by_cases hji : j = i <;> simp [F, hji, heatFactor_second_moment hs, heatFactor_mass hs]
  simp [hI, Finset.prod_ite_eq']

/-- The squared Euclidean norm has expectation 2ns against the heat density. -/
-- BEGIN READER heatDensity_second_moment
theorem heatDensity_second_moment {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∫ x : Space n, heatDensity s x * ‖x‖^2 = 2 * n * s := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  rw [integral_finsetSum]
  · simp [coordinate_second_moment hs]
    ring
  · intro i _
    apply Integrable.of_integral_ne_zero
    rw [coordinate_second_moment hs]
    positivity
-- END READER heatDensity_second_moment

/-- The product density has the usual rotationally symmetric Euclidean formula. -/
-- BEGIN READER heatDensity_radial
theorem heatDensity_radial {s : ℝ} (hs : 0 < s) {n : ℕ} (x : Space n) :
    heatDensity s x = perelmanDensityPrefactor n s * Real.exp (-(‖x‖^2)/(4*s)) := by
  have hpos : 0 < 4*Real.pi*s := by positivity
  unfold heatDensity heatFactor perelmanDensityPrefactor
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum]
  congr 1
  · change ((Real.sqrt (4*Real.pi*s))⁻¹)^n = (4*Real.pi*s)^(-(n : ℝ)/2)
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hpos.le, ← Real.rpow_neg hpos.le]
    congr 1
    ring
  · congr 1
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_div, Finset.sum_neg_distrib]
-- END READER heatDensity_radial

/-- Potential representing heat at width s when entropy uses the independent scale τ. -/
def potential {n : ℕ} (τ s : ℝ) (x : Space n) : ℝ :=
  ‖x‖^2 / (4*s) + (n : ℝ)/2 * Real.log (s/τ)

-- BEGIN READER perelmanDensity_eq_heatDensity
theorem perelmanDensity_eq_heatDensity {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ)
    {n : ℕ} (x : Space n) : perelmanDensity n τ (potential τ s) x = heatDensity s x := by
  rw [heatDensity_radial hs]
  unfold perelmanDensity perelmanDensityPrefactor potential
  change (4*Real.pi*τ)^(-(n : ℝ)/2) * _ = (4*Real.pi*s)^(-(n : ℝ)/2) * _
  rw [Real.rpow_def_of_pos (by positivity : 0 < 4*Real.pi*τ),
      Real.rpow_def_of_pos (by positivity : 0 < 4*Real.pi*s), ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.log_mul (by positivity) hτ.ne', Real.log_mul (by positivity) hs.ne',
    Real.log_div hs.ne' hτ.ne']
  ring
-- END READER perelmanDensity_eq_heatDensity

-- BEGIN READER potential_hasGradientAt
theorem potential_hasGradientAt {s τ : ℝ} {n : ℕ} (x : Space n) :
    HasGradientAt (potential τ s) ((2*s)⁻¹ • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const ((4*s)⁻¹)).add_const
    ((n : ℝ)/2 * Real.log (s/τ))
  have hmap : InnerProductSpace.toDual ℝ (Space n) ((2*s)⁻¹ • x) =
      (4*s)⁻¹ • (2 : ℕ) • (innerSL ℝ x) := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, two_smul]
    ring
  rw [hmap]
  unfold potential
  simp only [div_eq_mul_inv] at h ⊢
  exact h
-- END READER potential_hasGradientAt

-- BEGIN READER gradient_norm_sq
theorem gradient_norm_sq {s τ : ℝ} {n : ℕ} (x : Space n) :
    ‖gradient (potential τ s) x‖^2 = ‖x‖^2/(4*s^2) := by
  rw [(potential_hasGradientAt x).gradient, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inv_pow, mul_pow]
  ring
-- END READER gradient_norm_sq

/-- Evaluate the pinned entropy integral on Euclidean volume, the flat scalar curvature,
and the squared norm of the gradient of the actual potential. -/
def flatW (n : ℕ) (τ s : ℝ) : ℝ :=
  wFunctional (volume : Measure (Space n)) n τ (fun _ => 0)
    (fun x => ‖gradient (potential τ s) x‖^2) (potential τ s)

-- BEGIN READER flatW_value
theorem flatW_value {n : ℕ} (hn : 0 < n) {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ) :
    flatW n τ s = (n : ℝ)/2 * (τ/s - 1 - Real.log (τ/s)) := by
  let A := τ/(4*s^2) + 1/(4*s)
  let B := (n : ℝ)/2 * Real.log (s/τ) - n
  have hnonzero : (2 : ℝ) * n * s ≠ 0 := by positivity
  have hm : Integrable (fun x : Space n => heatDensity s x) := by
    apply Integrable.of_integral_ne_zero
    rw [heatDensity_mass hs]
    norm_num
  have h2 : Integrable (fun x : Space n => heatDensity s x * ‖x‖^2) := by
    apply Integrable.of_integral_ne_zero
    rwa [heatDensity_second_moment hs]
  have hmeas : Measurable
      (fun x : Space n => ENNReal.ofReal (perelmanDensity n τ (potential τ s) x)) := by
    simp_rw [perelmanDensity_eq_heatDensity hs hτ, heatDensity_radial hs]
    fun_prop
  unfold flatW
  rw [wFunctional_base _ _ _ _ _ _ hτ.le hmeas.aemeasurable]
  have heq (x : Space n) : perelmanDensity n τ (potential τ s) x *
      wEntropyBracket n τ (fun _ => 0) (fun x => ‖gradient (potential τ s) x‖^2)
        (potential τ s) x =
      (heatDensity s x * ‖x‖^2) * A + heatDensity s x * B := by
    rw [perelmanDensity_eq_heatDensity hs hτ]
    simp only [wEntropyBracket, zero_add, gradient_norm_sq, potential, A, B]
    ring
  simp_rw [heq]
  rw [integral_add (h2.mul_const _) (hm.mul_const _), integral_mul_const, integral_mul_const,
    heatDensity_mass hs, heatDensity_second_moment hs]
  dsimp [A, B]
  rw [Real.log_div hτ.ne' hs.ne', Real.log_div hs.ne' hτ.ne']
  field_simp
  ring
-- END READER flatW_value

/-- Among Gaussian tests the matched heat scale has the unique zero in positive dimension. -/
-- BEGIN READER flatW_zero_iff
theorem flatW_zero_iff {n : ℕ} (hn : 0 < n) {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ) :
    flatW n τ s = 0 ↔ τ = s := by
  rw [flatW_value hn hs hτ]
  constructor
  · intro h
    by_contra he
    have hne : τ/s ≠ 1 := by simpa [div_eq_one_iff_eq hs.ne'] using he
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hτ hs) hne
    have : 0 < (n : ℝ)/2 * (τ/s - 1 - Real.log (τ/s)) :=
      mul_pos (by positivity) (by linarith)
    linarith
  · rintro rfl
    simp [hs.ne']
-- END READER flatW_zero_iff

/-- The entropy decreases in backward time for a heat density of width τ+c.
The slope equals the explicitly integrated negative soliton square. -/
-- BEGIN READER flatW_heat_derivative
theorem flatW_heat_derivative {n : ℕ} (hn : 0 < n) (c : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hs : 0 < τ + c) :
    HasDerivAt (fun u => flatW n u (u+c)) (-(n : ℝ)*c^2/(2*τ*(τ+c)^2)) τ := by
  have ds := (hasDerivAt_id τ).add_const c
  have da := (hasDerivAt_id τ).div ds hs.ne'
  have dl := (Real.hasDerivAt_log (div_pos hτ hs).ne').comp τ da
  have hw := ((da.sub_const 1).sub dl).const_mul ((n : ℝ)/2)
  have hloc : (fun u => flatW n u (u+c)) =ᶠ[nhds τ]
      (fun u => (n : ℝ)/2*(u/(u+c)-1-Real.log (u/(u+c)))) := by
    filter_upwards [lt_mem_nhds hτ, lt_mem_nhds (by linarith : -c < τ)] with u hu huc
    exact flatW_value hn (by linarith) hu
  apply (hw.congr_of_eventuallyEq hloc).congr_deriv
  dsimp
  field_simp
  ring
-- END READER flatW_heat_derivative

/-- The probability density used in the entropy integral is the Euclidean heat kernel. -/
-- BEGIN READER heatDensity_eq_heatKernel
theorem heatDensity_eq_heatKernel {s : ℝ} (hs : 0 < s) {n : ℕ} (x : Space n) :
    heatDensity s x = heatKernel s x := by
  rw [heatDensity_radial hs]
  unfold heatKernel heatScale baseHeat baseHeatMass perelmanDensityPrefactor
  rw [show Module.finrank ℝ (Space n) = n from finrank_euclideanSpace_fin]
  rw [← mul_assoc]
  congr 1
  · have hπ : Real.pi / (4 : ℝ)⁻¹ = 4 * Real.pi := by ring
    rw [hπ]
    change (4 * Real.pi * s)^(-(n : ℝ)/2) = _
    rw [Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) hs.le, mul_comm,
      Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le, ← Real.rpow_neg hs.le,
      ← Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi)]
    congr 2 <;> ring
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt hs.le]
    congr 1
    ring
-- END READER heatDensity_eq_heatKernel

/-- The time derivative equals the actual Euclidean Laplacian of the same density. -/
-- BEGIN READER heatDensity_heat_equation
theorem heatDensity_heat_equation {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    (x : Space n) : HasDerivAt (fun t => heatDensity t x) ((Δ (heatDensity s)) x) s := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have spatial : (heatDensity s : Space n → ℝ) = heatKernel s :=
    funext (heatDensity_eq_heatKernel hs)
  have timeEq : (fun t => heatDensity t x) =ᶠ[nhds s] (fun t => heatKernel t x) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact heatDensity_eq_heatKernel ht x
  have d1 : fderiv ℝ (heatKernel s : Space n → ℝ) = heatD1Map s :=
    funext fun y => (heatKernel_hasFDeriv y).fderiv
  rw [spatial, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (stdOrthonormalBasis ℝ (Space n))]
  simpa only [iteratedFDeriv_two_apply, d1, (heatD1Map_hasFDeriv s x).fderiv,
    Matrix.cons_val_zero, Matrix.cons_val_one, heatD2CurriedMap_apply] using
    (heatKernel_heatEq hs x).congr_of_eventuallyEq timeEq
-- END READER heatDensity_heat_equation

/-- The Euclidean Hessian, as derivative of the gradient, is a multiple of the identity. -/
-- BEGIN READER potential_hessian
theorem potential_hessian {s τ : ℝ} {n : ℕ} (x : Space n) :
    fderiv ℝ (gradient (potential τ s)) x = (2*s)⁻¹ • ContinuousLinearMap.id ℝ (Space n) := by
  have hg : gradient (potential τ s : Space n → ℝ) =
      (fun y : Space n => (2*s)⁻¹ • y) := funext fun y => (potential_hasGradientAt y).gradient
  rw [hg]
  exact ((2*s)⁻¹ • ContinuousLinearMap.id ℝ (Space n)).hasFDerivAt.fderiv
-- END READER potential_hessian

/-- Integrate the squared norm column by column in an orthonormal basis.
The backward entropy derivative is minus twice the scale times this integral. -/
-- BEGIN READER flatW_heat_square
theorem flatW_heat_square {n : ℕ} (hn : 0 < n) (c : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hs : 0 < τ + c) : HasDerivAt (fun u => flatW n u (u+c))
      (-2*τ * ∫ x : Space n, heatDensity (τ+c) x *
        ∑ i, ‖(fderiv ℝ (gradient (potential τ (τ+c))) x)
          ((EuclideanSpace.basisFun (Fin n) ℝ) i) -
          (2*τ)⁻¹ • (EuclideanSpace.basisFun (Fin n) ℝ) i‖^2) τ := by
  apply (flatW_heat_derivative hn c hτ hs).congr_deriv
  have he (x : Space n) (i : Fin n) :
      ‖(fderiv ℝ (gradient (potential τ (τ+c))) x)
          ((EuclideanSpace.basisFun (Fin n) ℝ) i) -
          (2*τ)⁻¹ • (EuclideanSpace.basisFun (Fin n) ℝ) i‖^2 =
      ((2*(τ+c))⁻¹ - (2*τ)⁻¹)^2 := by
    simp only [potential_hessian, smul_apply, ContinuousLinearMap.id_apply,
      ← sub_smul, norm_smul, Real.norm_eq_abs, OrthonormalBasis.norm_eq_one, mul_one, sq_abs]
  simp_rw [he]
  rw [integral_mul_const, heatDensity_mass hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring
-- END READER flatW_heat_square

#print axioms heatDensity_radial
#print axioms heatDensity_mass
#print axioms heatDensity_second_moment
#print axioms perelmanDensity_eq_heatDensity
#print axioms potential_hasGradientAt
#print axioms gradient_norm_sq
#print axioms flatW_value
#print axioms flatW_zero_iff
#print axioms flatW_heat_derivative

#print axioms heatDensity_eq_heatKernel
#print axioms heatDensity_heat_equation
#print axioms potential_hessian
#print axioms flatW_heat_square

end RicciFlow.Entropy.FlatGaussian
