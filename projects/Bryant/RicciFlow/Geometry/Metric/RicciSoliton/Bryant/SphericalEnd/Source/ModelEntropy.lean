/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.DensityInverse
import DifferentialGeometry.Geometry.Metric.Sphere.Round.TotalArea

/-! # Nash entropies of the Gaussian product models in dimension four

In the normalization of Bamler–Chow–Deng–Ma–Zhang, Proposition 3.1, backward
time one gives axial variance two and spherical radii two and √2 in dimensions
three and two. Perelman's normalized potential has Nash entropy `∫ f dν - 2`.
The polar volumes below use Mathlib's surface measure `volume.toSphere`. The
order-dependent integral formulas compute on the covering product with an invariant
potential. Identification of an abstract tangent flow with this measured model and
transport of entropy through F-convergence are separate geometric statements.

References: Bamler, *Structure theory of non-collapsed limits of Ricci flows*,
arXiv:2009.03243v2, Definition 4.27, and Bamler–Chow–Deng–Ma–Zhang,
*Four-dimensional steady gradient Ricci solitons with 3-cylindrical tangent flows
at infinity*, arXiv:2102.04649v2, Propositions 3.1–3.2.
-/

open MeasureTheory ProbabilityTheory Real Set
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ENNReal NNReal BigOperators Manifold
noncomputable section
namespace BryantBlueprint

/-- The time-one axial heat distribution in Cartesian coordinates. -/
def axialGaussian (p : ℕ) : Measure (Fin p → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 2)

instance (p : ℕ) : IsProbabilityMeasure (axialGaussian p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin p => gaussianReal 0 2)))

/-- The Cartesian Gaussian probability has the product of the variance-two
Gaussian densities relative to the usual product Lebesgue volume. -/
theorem axialGaussian_eq_withDensity (p : ℕ) :
    axialGaussian p = (Measure.pi (fun _ : Fin p => (volume : Measure ℝ))).withDensity
      (fun z => ENNReal.ofReal (∏ i, gaussianPDFReal 0 2 (z i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep
      (fun i : Fin p => (integrable_gaussianPDFReal 0 2).restrict (s := s i)))
      (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ =>
        gaussianPDFReal_nonneg 0 2 (z i)), integral_fintype_prod_eq_prod]
  simp_rw [gaussianReal_apply_eq_integral 0 (by norm_num : (2 : ℝ≥0) ≠ 0)]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg 0 2))

private theorem gaussian_integral_sq : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 2 = 2 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 2)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

private theorem gaussian_integrable_sq : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 2) :=
  (memLp_id_gaussianReal (μ := 0) (v := 2) 2).integrable_sq

private theorem axial_integrable_sq (p : ℕ) (i : Fin p) :
    Integrable (fun z : Fin p → ℝ => z i ^ 2) (axialGaussian p) :=
  (measurePreserving_eval (fun _ : Fin p => gaussianReal 0 2) i).integrable_comp_of_integrable
    gaussian_integrable_sq

/-- Integrating the actual normalized quadratic potential over a compact probability
factor and `p` independent axial Gaussians gives the `p/2` contribution to Nash entropy. -/
theorem integral_axial_potential {L : Type*} [MeasurableSpace L] (σ : Measure L)
    [IsProbabilityMeasure σ] (p : ℕ) (c : ℝ) :
    ∫ z : L × (Fin p → ℝ), (c + (∑ i, z.2 i ^ 2) / 4) ∂σ.prod (axialGaussian p) =
      c + p / 2 := by
  have hsq (i : Fin p) : ∫ z : Fin p → ℝ, z i ^ 2 ∂axialGaussian p = 2 := by
    have hm := measurePreserving_eval (fun _ : Fin p => gaussianReal 0 2) i
    rw [← gaussian_integral_sq, ← hm.map_eq, integral_map hm.measurable.aemeasurable
      (show AEStronglyMeasurable (fun z : ℝ => z ^ 2) _ from (by fun_prop : Measurable _)
        |>.aestronglyMeasurable)]
    rfl
  rw [integral_fun_snd (fun z : Fin p → ℝ => c + (∑ i, z i ^ 2) / 4)]
  have hsum := integrable_finsetSum Finset.univ (fun i _ => axial_integrable_sq p i)
  rw [integral_add (integrable_const c) (hsum.div_const 4), integral_div,
    integral_finsetSum _ fun i _ => axial_integrable_sq p i]
  simp [hsq]
  ring

/-- Polar surface measure of the unit three-sphere in Euclidean four-space. -/
theorem polar_area_sphere_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real univ = 2 * π ^ 2 := by
  rw [Measure.toSphere_real_apply_univ, measureReal_def,
    InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
  simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ π ^ 2 / 2)]
  ring

/-- Polar surface measure of the unit two-sphere in Euclidean three-space. -/
theorem polar_area_sphere_two :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ = 4 * π := by
  rw [Measure.toSphere_real_apply_univ, measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  ring

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- For the unit two-sphere the total mass computed in polar coordinates agrees
with the pinned intrinsic Riemannian volume of the round tensor. -/
theorem polar_area_two_eq_round_volume :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ =
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (DifferentialGeometry.Geometry.roundMetric (n := 2))).real univ := by
  rw [polar_area_sphere_two]
  exact DifferentialGeometry.Geometry.riemannianVolumeMeasure_roundMetric_sphere_univ_real_eq.symm

/-- The coordinate density relative to link volume times Lebesgue measure at backward
time one, where `V` is the total volume of the compact link in its shrinking metric. -/
def productShrinkerDensity {L : Type*} (p : ℕ) (V : ℝ) (z : L × (Fin p → ℝ)) : ℝ :=
  V⁻¹ * ∏ i, gaussianPDFReal 0 2 (z.2 i)

/-- The actual weighted Perelman measure of the product density, computed relative
to a finite link measure and standard Cartesian volume. The link law on the right
is its normalized volume when `V` is the link volume. -/
theorem productShrinker_weightedMeasure {L : Type*} [MeasurableSpace L] (σ : Measure L)
    [IsFiniteMeasure σ] (p : ℕ) {V : ℝ} (hV : 0 < V) :
    perelmanWeightedMeasure (σ.prod (Measure.pi fun _ : Fin p => (volume : Measure ℝ)))
      4 1 (perelmanPotential 4 1 (productShrinkerDensity p V)) =
      ((ENNReal.ofReal V⁻¹) • σ).prod (axialGaussian p) := by
  have hp (z : L × (Fin p → ℝ)) : 0 < productShrinkerDensity p V z :=
    mul_pos (inv_pos.mpr hV) (Finset.prod_pos fun i _ =>
      gaussianPDFReal_pos 0 2 (z.2 i) (by norm_num))
  rw [perelmanWeightedMeasure, density_potential 4 _ (by norm_num) hp,
    axialGaussian_eq_withDensity, ← withDensity_const]
  rw [prod_withDensity]
  · congr 1
    funext z
    exact ENNReal.ofReal_mul (inv_nonneg.mpr hV.le)
  · exact measurable_const
  · fun_prop

/-- When `V` is the actual mass of the link, the Perelman measure is normalized. -/
theorem productShrinker_weightedMeasure_univ {L : Type*} [MeasurableSpace L]
    (σ : Measure L) [IsFiniteMeasure σ] (p : ℕ) {V : ℝ} (hV : 0 < V)
    (hvol : σ.real univ = V) :
    perelmanWeightedMeasure (σ.prod (Measure.pi fun _ : Fin p => (volume : Measure ℝ)))
      4 1 (perelmanPotential 4 1 (productShrinkerDensity p V)) univ = 1 := by
  rw [productShrinker_weightedMeasure σ p hV, ← univ_prod_univ, Measure.prod_prod,
    measure_univ (μ := axialGaussian p), mul_one, Measure.smul_apply, smul_eq_mul, ← hvol,
    ENNReal.ofReal_inv_of_pos (hvol ▸ hV), measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.inv_mul_cancel (by intro he; simp [measureReal_def, he] at hvol; linarith)
    (measure_ne_top _ _)

private theorem log_gaussian_time_one (x : ℝ) :
    log (gaussianPDFReal 0 2 x) = -(log (4 * π)) / 2 - x ^ 2 / 4 := by
  unfold gaussianPDFReal
  norm_num only [NNReal.coe_ofNat, sub_zero]
  rw [log_mul (by positivity) (exp_pos _).ne', log_inv, log_sqrt (by positivity), log_exp]
  ring_nf

private theorem potential_product_time_one {L : Type*} (p : ℕ) {V : ℝ} (hV : 0 < V)
    (z : L × (Fin p → ℝ)) :
    perelmanPotential 4 1 (productShrinkerDensity p V) z =
      (log V - (4 - (p : ℝ)) / 2 * log (4 * π)) + (∑ i, z.2 i ^ 2) / 4 := by
  have hpdf (i : Fin p) := (gaussianPDFReal_pos 0 2 (z.2 i) (by norm_num)).ne'
  rw [perelmanPotential, productShrinkerDensity, log_div (mul_ne_zero (inv_ne_zero hV.ne')
      (Finset.prod_ne_zero_iff.mpr fun i _ => hpdf i)) (prefactor_pos 4 (by norm_num)).ne',
    log_mul (inv_ne_zero hV.ne') (Finset.prod_ne_zero_iff.mpr fun i _ => hpdf i),
    log_inv, log_prod (fun i _ => hpdf i), log_prefactor 4 (by norm_num)]
  simp only [log_gaussian_time_one, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, mul_one, Nat.cast_ofNat]
  ring

/-- The Nash integral of the normalized model measure with its actual Perelman potential.
This formula also covers a finite quotient of a link upon using its quotient volume. -/
theorem nash_product_time_one {L : Type*} [MeasurableSpace L] (σ : Measure L)
    [IsProbabilityMeasure σ] (p : ℕ) {V : ℝ} (hV : 0 < V) :
    (∫ z : L × (Fin p → ℝ), perelmanPotential 4 1 (productShrinkerDensity p V) z
      ∂σ.prod (axialGaussian p)) - 2 =
      log V - (4 - (p : ℝ)) / 2 * (log (4 * π) + 1) := by
  simp_rw [potential_product_time_one p hV]
  rw [integral_axial_potential]
  ring

/-- With round radius 2 the three-dimensional link has the time-one density constant
coming from eight times the polar unit-sphere area, divided by the covering degree. -/
theorem nash_threeCylinder_time_one {L : Type*} [MeasurableSpace L] (σ : Measure L)
    [IsProbabilityMeasure σ] {m : ℕ} (hm : 0 < m) :
    let V := 8 * (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real univ / m
    (∫ z : L × (Fin 1 → ℝ), perelmanPotential 4 1 (productShrinkerDensity 1 V) z
      ∂σ.prod (axialGaussian 1)) - 2 = log 2 + log π / 2 - 3 / 2 - log m := by
  dsimp only
  rw [polar_area_sphere_three, nash_product_time_one σ 1 (by positivity)]
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]
    norm_num
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, log_pow]
    norm_num
  rw [log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_mul (by norm_num) (by positivity), log_pow, log_mul (by norm_num) pi_pos.ne', h4, h8]
  norm_num
  ring

/-- With round radius √2 the two-dimensional link has twice the polar unit-sphere
area. The two-dimensional Gaussian is invariant under the axial reflection in the
order-two model, so its invariant potential can also be integrated on the cover. -/
theorem nash_twoCylinder_time_one {L : Type*} [MeasurableSpace L] (σ : Measure L)
    [IsProbabilityMeasure σ] {m : ℕ} (hm : 0 < m) :
    let V := 2 * (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ / m
    (∫ z : L × (Fin 2 → ℝ), perelmanPotential 4 1 (productShrinkerDensity 2 V) z
      ∂σ.prod (axialGaussian 2)) - 2 = log 2 - 1 - log m := by
  dsimp only
  rw [polar_area_sphere_two, nash_product_time_one σ 2 (by positivity),
    log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity)]
  norm_num
  ring

/-- On the cover of a Gaussian cone, the finite quotient order shifts the normalized
potential by the negative logarithm of the degree. -/
theorem nash_gaussianCone_time_one {L : Type*} [MeasurableSpace L] (σ : Measure L)
    [IsProbabilityMeasure σ] {m : ℕ} (hm : 0 < m) :
    (∫ z : L × (Fin 4 → ℝ), perelmanPotential 4 1 (productShrinkerDensity 4 ((m : ℝ)⁻¹)) z
      ∂σ.prod (axialGaussian 4)) - 2 = -log m := by
  rw [nash_product_time_one σ 4 (by positivity), log_inv]
  norm_num

/-- At the unquotiented three-cylinder, all the other possible model entropies lie
at least `(log π - 1)/2` below it. A link or flat quotient in this list has degree at
least two. The two-cylinder has maximal entropy among the alternatives. -/
theorem threeCylinder_entropy_gap (m : ℕ) (hm : 2 ≤ m) :
    let N₃ := log 2 + log π / 2 - 3 / 2
    let N₂ := log 2 - 1
    let δ := (log π - 1) / 2
    0 < δ ∧ N₂ = N₃ - δ ∧ N₃ - log m ≤ N₃ - δ ∧
      N₂ - log 2 ≤ N₃ - δ ∧ -log m ≤ N₃ - δ := by
  have hp := (log_lt_log (exp_pos 1) (exp_one_lt_three.trans pi_gt_three))
  rw [log_exp] at hp
  have hfour : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]
    norm_num
  have hpl := log_lt_log pi_pos pi_lt_four
  have hlt := log_lt_log (exp_pos 1) (exp_one_lt_three.trans (by norm_num : (3 : ℝ) < 4))
  rw [log_exp, hfour] at hlt
  rw [hfour] at hpl
  have hm' := log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ m by exact_mod_cast hm)
  have h2 := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  dsimp
  refine ⟨by linarith, by ring, by linarith, by linarith, by linarith⟩

end BryantBlueprint
