/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.RoundCylinder
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ModelEntropy

/-! # Pointed Nash entropy after adjoining a static Euclidean line

At any positive elapsed time the one-dimensional heat row has variance twice the
elapsed time. Consequently adjoining the Euclidean heat row leaves the pointed Nash
entropy unchanged. In particular the small-scale entropy calculation for the genuine
round shrinking cylinder reduces exactly to that of its compact spherical factor.
The product identity here begins with a product probability row. Applying it to
transition kernels at regular cylinder poles additionally uses their product formula.
See Bamler, arXiv:2009.03243v2, Theorem 15.45(c), for the small-scale entropy
criterion in the general noncollapsed limit setting.
-/

open MeasureTheory ProbabilityTheory Real
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ENNReal NNReal

noncomputable section
namespace BryantBlueprint

/-- The normalized potential splits additively under a product with the ordinary
Euclidean heat density based at `a`. -/
theorem perelmanPotential_mul_line_heat {X : Type*} (k : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (a : ℝ) {u : X → ℝ} (hu : ∀ x, 0 < u x) (z : X × ℝ) :
    perelmanPotential (k + 1) τ
      (fun p : X × ℝ => u p.1 * gaussianPDFReal a (2 * τ).toNNReal p.2) z =
    perelmanPotential k τ u z.1 + (z.2 - a) ^ 2 / (4 * τ) := by
  have hv : (2 * τ).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have hg := (gaussianPDFReal_pos a _ z.2 hv).ne'
  rw [perelmanPotential, perelmanPotential,
    log_div (mul_ne_zero (hu _).ne' hg) (prefactor_pos _ hτ).ne',
    log_div (hu _).ne' (prefactor_pos _ hτ).ne', log_mul (hu _).ne' hg,
    log_prefactor _ hτ, log_prefactor _ hτ]
  unfold gaussianPDFReal
  rw [Real.coe_toNNReal _ (by positivity), log_mul (by positivity) (exp_pos _).ne',
    log_inv, log_sqrt (by positivity), log_exp]
  rw [show 2 * π * (2 * τ) = 4 * π * τ by ring, show 2 * (2 * τ) = 4 * τ by ring]
  push_cast
  ring

/-- The entropy of the product row at any scale is exactly that of its original
factor. For a heat row one takes `ρ` to be the probability and `u` its volume density. -/
theorem nash_integral_mul_line_heat {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [IsProbabilityMeasure ρ] (k : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (a : ℝ) {u : X → ℝ} (hu : ∀ x, 0 < u x) (hi : Integrable (perelmanPotential k τ u) ρ) :
    (∫ z : X × ℝ, perelmanPotential (k + 1) τ
        (fun p : X × ℝ => u p.1 * gaussianPDFReal a (2 * τ).toNNReal p.2) z
      ∂ρ.prod (gaussianReal a (2 * τ).toNNReal)) - ((k : ℝ) + 1) / 2 =
      (∫ x, perelmanPotential k τ u x ∂ρ) - k / 2 := by
  let v := (2 * τ).toNNReal
  have hv : (v : ℝ) = 2 * τ := Real.coe_toNNReal _ (by positivity)
  have hq : Integrable (fun y : ℝ => (y - a) ^ 2 / (4 * τ)) (gaussianReal a v) :=
    (((memLp_id_gaussianReal (μ := a) (v := v) 2).sub (memLp_const a)).integrable_sq).div_const _
  have hsecond := variance_fun_id_gaussianReal (μ := a) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal, hv] at hsecond
  simp_rw [perelmanPotential_mul_line_heat k hτ a hu]
  have hi₁ : Integrable (fun z : X × ℝ => perelmanPotential k τ u z.1)
      (ρ.prod (gaussianReal a v)) := measurePreserving_fst.integrable_comp_of_integrable hi
  have hi₂ : Integrable (fun z : X × ℝ => (z.2 - a) ^ 2 / (4 * τ))
      (ρ.prod (gaussianReal a v)) := measurePreserving_snd.integrable_comp_of_integrable hq
  rw [integral_add hi₁ hi₂,
    integral_fun_fst, integral_fun_snd (fun y : ℝ => (y - a) ^ 2 / (4 * τ)),
    integral_div, hsecond]
  simp
  field_simp
  ring

/-- The explicit distinguished probability from the measured round-tangent definition
at time `-1` has the three-cylinder Nash value, using its polar link volume. -/
theorem nash_cylinderConjugate_neg_one :
    let V := 8 * (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ
    (∫ z : RoundCylinder, perelmanPotential 4 1
        (fun p : RoundCylinder => V⁻¹ * gaussianPDFReal 0 2 p.2) z
      ∂cylinderConjugate (-1)) - 2 = log 2 + log π / 2 - 3 / 2 := by
  dsimp only
  let area := (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere
  let σ := (area Set.univ)⁻¹ • area
  let V := 8 * area.real Set.univ
  have hVeq : V = 8 * (2 * π ^ 2) := congrArg (8 * ·) polar_area_sphere_three
  have hV : 0 < V := by rw [hVeq]; positivity
  let : NeZero area := ⟨Measure.toSphere_ne_zero _⟩
  let : IsProbabilityMeasure σ := inferInstanceAs (IsProbabilityMeasure ((area Set.univ)⁻¹ • area))
  have h := nash_integral_mul_line_heat σ 3 (τ := 1) (by norm_num) 0
    (u := fun _ => V⁻¹) (fun _ => inv_pos.mpr hV) (integrable_const _)
  change (∫ z : RoundCylinder, perelmanPotential 4 1
    (fun p : RoundCylinder => V⁻¹ * gaussianPDFReal 0 2 p.2) z
    ∂σ.prod (gaussianReal 0 (-2 * (-1 : ℝ)).toNNReal)) - 2 = _
  calc
    _ = (∫ z : RoundLink, perelmanPotential 3 1 (fun _ => V⁻¹) z ∂σ) - 3 / 2 := by
      convert h using 1
      all_goals norm_num
    _ = _ := ?_
  simp only [perelmanPotential, integral_const, probReal_univ, one_smul]
  rw [log_div (inv_ne_zero hV.ne') (prefactor_pos _ (by norm_num)).ne',
    log_inv, log_prefactor 3 (by norm_num), hVeq]
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]
    norm_num
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, log_pow]
    norm_num
  rw [log_mul (by norm_num) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow, mul_one, log_mul (by norm_num) pi_pos.ne', h4, h8]
  norm_num
  ring

end BryantBlueprint
