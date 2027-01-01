module

public import DGExt.Geometry.Sphere.Harmonics
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Appendix E: the splitting-normalization check

This file formalizes the two assertions of the paragraph
`\hypertarget{splitting-normalization-check}{}` of `paper/generic-type-i.tex`,
lines 29206--29216.

On the exact shrinking product cylinder `S²(√2) × ℝ` with metric
`g_cyl = dx² + 2 g_{S²}` (so the scalar curvature is `1` and the area of the
sphere factor is `8π`), the shrinker normalization `R + |∇f|² = f` forces the
constant in `f(x) = c + x²/4` to be `c = 1`, while the unit-probability-mass
normalization

`∫ (4π)^{-3/2} e^{-f} dV_{g_cyl} = 1`

forces `c = log 2`.  The two potentials differ by the model entropy
`Θ = log 2 - 1`, and their first and second derivatives agree.

The second assertion concerns the normalization discrepancy with the external
paper [FL, Example 2.1, (6.51) and Claim 6.23]: if the central value of the
primed potential is `log 2 + o(1)` and `f₀ = 1 + u₁²/4 ≥ 1`, then on the
central sphere the difference `|f' - f₀|` has liminf at least `1 - log 2 > 0`,
so a printed bound asserting that this difference vanishes cannot hold.
Adding `Θ` to `f₀` and to its central level removes the constant discrepancy.

The analytic content is stated in the axial coordinate `x`: the sphere factor
contributes only its area `8π`, and `∫_ℝ e^{-x²/4} dx = 2√π`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

namespace GenericTypeI

open scoped Manifold

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-! ### The model cylinder and its two normalizations -/

/-- The area of the round sphere `S²(√2)`, equal to `8π`.  The scalar value is proved equal to
the Riemannian area `DifferentialGeometry.Geometry.Sphere.volume_roundMetric_scaled_real` in
`sphereArea_eq_volume_roundMetric_scaled` below. -/
def sphereArea : ℝ := 8 * Real.pi

/-- The scalar `sphereArea` is the real-valued Riemannian area of the round sphere `S²(√2)`
with metric `scaleMetric 2 (roundMetric)`, proved in
`DGExt/Geometry/Sphere/Harmonics.lean`. -/
lemma sphereArea_eq_volume_roundMetric_scaled :
    sphereArea =
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
        (↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
        (DifferentialGeometry.scaleMetric 2
          DifferentialGeometry.Geometry.Sphere.two_pos
          (DifferentialGeometry.Geometry.roundMetric
            (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))).real
        Set.univ := by
  rw [DifferentialGeometry.Geometry.Sphere.volume_roundMetric_scaled_real]
  rfl

abbrev sphereS2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local instance : MeasurableSpace sphereS2 := borel sphereS2
local instance : BorelSpace sphereS2 := ⟨rfl⟩

/-- The Riemannian volume measure on the round sphere `S²(√2)`. -/
def sphereVolume : Measure sphereS2 :=
  DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2)))
    (↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (DifferentialGeometry.scaleMetric 2
      DifferentialGeometry.Geometry.Sphere.two_pos
      (DifferentialGeometry.Geometry.roundMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))

instance : IsFiniteMeasure sphereVolume := by
  unfold sphereVolume
  exact
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _

/-- The product measure on the model cylinder `S²(√2) × ℝ` (written with the axial line
first): the product of Lebesgue measure on the axial coordinate and the Riemannian volume
measure on the sphere factor.  This is the product-volume model of
`dV_{g_cyl} = dx · dV_{S²(√2)}`. -/
def cylinderMeasure : Measure (ℝ × sphereS2) := volume.prod sphereVolume

/-- The total mass of the sphere factor is the scalar `sphereArea = 8π`. -/
lemma sphereVolume_real_univ : sphereVolume.real Set.univ = sphereArea := by
  unfold sphereVolume sphereArea
  rw [Measure.real_def]
  rw [DifferentialGeometry.Geometry.Sphere.volume_roundMetric_scaled]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- The potential `f_shrink(x) = 1 + x²/4` selected by the shrinker normalization
`R + |∇f|² = f` on the exact product cylinder, where `R = 1`. -/
def shrinkerPotential (x : ℝ) : ℝ := 1 + x ^ 2 / 4

/-- The scalar curvature of the round product cylinder `S²(√2) × ℝ` in the axial model.
The sphere factor is `scaleMetric 2 (roundMetric)`, whose scalar curvature is `1`. -/
def cylinderScalarCurvature : ℝ := 1

/-- The squared axial gradient of an axial potential `f` on the cylinder:
`|∇f|² = (f')²`. -/
def axialGradientSq (f : ℝ → ℝ) (x : ℝ) : ℝ := (deriv f x) ^ 2

/-- The shrinker equation `R + |∇f|² = f` in the axial model. -/
def ShrinkerEquationHolds (f : ℝ → ℝ) : Prop :=
  ∀ x, cylinderScalarCurvature + axialGradientSq f x = f x

/-- The potential `f_prob(x) = log 2 + x²/4` selected by the unit-probability-mass
normalization on the exact product cylinder. -/
def probabilityPotential (x : ℝ) : ℝ := Real.log 2 + x ^ 2 / 4

/-- The model entropy `Θ = log 2 - 1`, the difference of the two normalizations. -/
def modelEntropy : ℝ := Real.log 2 - 1

/-- The axial Gaussian integral `∫_ℝ exp(-(c + x²/4)) dx`. -/
def gaussianIntegral (c : ℝ) : ℝ := ∫ x : ℝ, Real.exp (-(c + x ^ 2 / 4))

/-- The unit-mass normalization of the model cylinder, as the actual integral over the
product measure `cylinderMeasure`:
`(4π)^{-3/2} · ∫_{S²(√2) × ℝ} exp(-(c + x²/4)) dV_{g_cyl}`. -/
def cylinderNormalization (c : ℝ) : ℝ :=
  (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
    ∫ p : ℝ × sphereS2, Real.exp (-(c + p.1 ^ 2 / 4)) ∂cylinderMeasure

/-! ### Elementary facts about the model integrals and potentials -/

lemma deriv_affine_quadratic (c x : ℝ) :
    deriv (fun y : ℝ => c + y ^ 2 / 4) x = x / 2 := by
  rw [deriv_const_add, deriv_div_const]
  rw [show (fun y : ℝ => y ^ 2) = (fun y => y) ^ 2 by rfl]
  rw [deriv_pow (by fun_prop)]
  norm_num
  ring

lemma deriv_shrinkerPotential : deriv shrinkerPotential = fun x : ℝ => x / 2 := by
  funext x
  unfold shrinkerPotential
  exact deriv_affine_quadratic 1 x

lemma deriv_probabilityPotential : deriv probabilityPotential = fun x : ℝ => x / 2 := by
  funext x
  unfold probabilityPotential
  exact deriv_affine_quadratic (Real.log 2) x

lemma deriv_deriv_shrinkerPotential : deriv (deriv shrinkerPotential) = fun _ : ℝ => 1 / 2 := by
  rw [deriv_shrinkerPotential]
  funext x
  rw [deriv_div_const, deriv_id'']

lemma deriv_deriv_probabilityPotential :
    deriv (deriv probabilityPotential) = fun _ : ℝ => 1 / 2 := by
  rw [deriv_probabilityPotential]
  funext x
  rw [deriv_div_const, deriv_id'']

lemma exp_neg_log_two : Real.exp (-Real.log 2) = 1 / 2 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

lemma integral_exp_neg_quarter_sq :
    (∫ x : ℝ, Real.exp (-(x ^ 2 / 4))) = 2 * Real.sqrt Real.pi := by
  have h := integral_gaussian (1 / 4 : ℝ)
  have h1 : (fun x : ℝ => Real.exp (-(x ^ 2 / 4))) =
      (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) := by
    ext x
    ring_nf
  rw [h1, h]
  have h2 : Real.pi / (1 / 4 : ℝ) = 4 * Real.pi := by
    rw [div_eq_mul_inv]
    norm_num
    ring
  rw [h2]
  rw [show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by norm_num]
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2)]
  have h4 : Real.sqrt ((2 : ℝ) ^ 2) = 2 := by
    rw [Real.sqrt_sq_eq_abs]
    norm_num
  rw [h4]

lemma gaussianIntegral_eq (c : ℝ) :
    gaussianIntegral c = Real.exp (-c) * (2 * Real.sqrt Real.pi) := by
  unfold gaussianIntegral
  have h1 : (fun x : ℝ => Real.exp (-(c + x ^ 2 / 4))) =
      (fun x : ℝ => Real.exp (-c) * Real.exp (-(x ^ 2 / 4))) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1, integral_const_mul, integral_exp_neg_quarter_sq]

lemma cylinderIntegral_eq (c : ℝ) :
    (∫ p : ℝ × sphereS2, Real.exp (-(c + p.1 ^ 2 / 4)) ∂cylinderMeasure) =
      gaussianIntegral c * sphereArea := by
  unfold cylinderMeasure
  have h : (fun p : ℝ × sphereS2 => Real.exp (-(c + p.1 ^ 2 / 4))) =
      (fun p : ℝ × sphereS2 =>
        (fun x : ℝ => Real.exp (-(c + x ^ 2 / 4))) p.1 *
          (fun _ : sphereS2 => (1 : ℝ)) p.2) := by
    ext p
    simp
  have h3 := integral_prod_mul (μ := volume) (ν := sphereVolume)
    (f := fun x : ℝ => Real.exp (-(c + x ^ 2 / 4)))
    (g := fun _ : sphereS2 => (1 : ℝ))
  rw [h, h3]
  rw [integral_const]
  simp [gaussianIntegral, sphereVolume_real_univ]

lemma cylinderNormalization_eq (c : ℝ) :
    cylinderNormalization c = 2 * Real.exp (-c) := by
  unfold cylinderNormalization
  rw [cylinderIntegral_eq, gaussianIntegral_eq]
  unfold sphereArea
  have hpow : (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (8 * Real.pi) *
      (2 * Real.sqrt Real.pi) = 2 := by
    have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
    have h3 : (4 * Real.pi) ^ (3 / 2 : ℝ) = 8 * Real.pi * Real.sqrt Real.pi := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
      rw [Real.rpow_add hpos, Real.rpow_one]
      rw [show (4 * Real.pi) ^ (1 / 2 : ℝ) = Real.sqrt (4 * Real.pi) by
        rw [Real.sqrt_eq_rpow]]
      rw [show Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi by
        rw [show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by norm_num]
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2)]
        have h4 : Real.sqrt ((2 : ℝ) ^ 2) = 2 := by
          rw [Real.sqrt_sq_eq_abs]
          norm_num
        rw [h4]]
      ring
    rw [show (-(3 : ℝ) / 2) = -(3 / 2) by norm_num, Real.rpow_neg (le_of_lt hpos), h3]
    field_simp
  calc
    (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
        ((Real.exp (-c) * (2 * Real.sqrt Real.pi)) * (8 * Real.pi)) =
        Real.exp (-c) * ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * (8 * Real.pi) *
          (2 * Real.sqrt Real.pi)) := by ring
    _ = Real.exp (-c) * 2 := by rw [hpow]
    _ = 2 * Real.exp (-c) := by ring

lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  linarith

lemma one_le_shrinkerPotential (x : ℝ) : 1 ≤ shrinkerPotential x := by
  unfold shrinkerPotential
  nlinarith [sq_nonneg x]

lemma shrinkerPotential_central : shrinkerPotential 0 = 1 := by
  unfold shrinkerPotential
  norm_num

lemma shrinkerPotential_add_entropy : shrinkerPotential 0 + modelEntropy = Real.log 2 := by
  unfold shrinkerPotential modelEntropy
  norm_num

/-! ### The exact-product normalization statement -/

/-- The exact-product part of `splitting-normalization-check` (`paper/generic-type-i.tex`,
lines 29206--29209): the shrinker normalization forces `c = 1`, the unit-mass
normalization forces `c = log 2`, the two potentials differ by `Θ = log 2 - 1`, and their
gradients and Hessians agree.

This is the **axial scalar reduction**: `cylinderScalarCurvature` is the scalar curvature `R`
of the round sphere factor (`1`), and `axialGradientSq` is `|∇f|² = (f')²` for an axial
potential; the shrinker equation is stated as `ShrinkerEquationHolds`.  The Riemannian metric
`g_cyl`, the geometric gradient `∇f`, and the Hessian are not constructed.  The unit-mass side
is the actual product measure `cylinderMeasure = volume.prod sphereVolume`, but the identity
`dV_{g_cyl} = dx · dV_{S²(√2)}` is not re-derived from `g_cyl`. -/
def SplittingNormalizationExactProductStatement : Prop :=
  (∀ c : ℝ, ShrinkerEquationHolds (fun y : ℝ => c + y ^ 2 / 4) ↔ c = 1) ∧
    (∀ c : ℝ, cylinderNormalization c = 1 ↔ c = Real.log 2) ∧
    (∀ x : ℝ, probabilityPotential x - shrinkerPotential x = modelEntropy) ∧
    (deriv probabilityPotential = deriv shrinkerPotential) ∧
    (deriv (deriv probabilityPotential) = deriv (deriv shrinkerPotential))

/-- The exact-product normalization check of Appendix E. -/
theorem splitting_normalization_exact_product :
    SplittingNormalizationExactProductStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    constructor
    · intro h
      unfold ShrinkerEquationHolds at h
      have h0 := h 0
      unfold cylinderScalarCurvature axialGradientSq at h0
      rw [deriv_affine_quadratic] at h0
      norm_num at h0
      linarith
    · intro hc x
      subst hc
      unfold cylinderScalarCurvature axialGradientSq
      rw [deriv_affine_quadratic]
      ring
  · intro c
    rw [cylinderNormalization_eq]
    constructor
    · intro h
      have hexp : Real.exp (-c) = 1 / 2 := by linarith
      have hexp' : Real.exp (-c) = Real.exp (-Real.log 2) := by
        rw [exp_neg_log_two]
        exact hexp
      have hc' : -c = -Real.log 2 := Real.exp_injective hexp'
      linarith
    · intro hc
      subst hc
      rw [exp_neg_log_two]
      norm_num
  · intro x
    unfold probabilityPotential shrinkerPotential modelEntropy
    ring
  · rw [deriv_probabilityPotential, deriv_shrinkerPotential]
  · rw [deriv_deriv_probabilityPotential, deriv_deriv_shrinkerPotential]

/-! ### The normalization-discrepancy statement -/

/-- The discrepancy part of `splitting-normalization-check` (`paper/generic-type-i.tex`,
lines 29210--29216), in function form: for any sequence of axial functions `f' k : ℝ → ℝ`
whose central values tend to `log 2`, the pointwise central-sphere inequality holds at every
axial coordinate, `liminf |f' k 0 - f₀(0)| ≥ 1 - log 2 > 0`, the absolute difference cannot
tend to zero, and adding `Θ` to `f₀` and its central level makes it tend to zero. -/
def SplittingNormalizationDiscrepancyStatement : Prop :=
  (1 - Real.log 2 > 0) ∧
    (∀ f' : ℕ → ℝ → ℝ, Tendsto (fun k => f' k 0) atTop (𝓝 (Real.log 2)) →
      (∀ u₁ : ℝ, 1 ≤ shrinkerPotential u₁) ∧
        (∀ (u₁ : ℝ) (k : ℕ),
          |f' k u₁ - shrinkerPotential u₁| ≥ shrinkerPotential u₁ - f' k u₁) ∧
        (Filter.liminf (fun k => |f' k 0 - shrinkerPotential 0|) atTop ≥
          1 - Real.log 2) ∧
        (¬ Tendsto (fun k => |f' k 0 - shrinkerPotential 0|) atTop (𝓝 0)) ∧
        (Tendsto (fun k => |f' k 0 - (shrinkerPotential 0 + modelEntropy)|) atTop (𝓝 0))) ∧
    (shrinkerPotential 0 + modelEntropy = Real.log 2)

/-- The liminf bound behind the discrepancy statement. -/
lemma liminf_abs_sub_central_ge (f' : ℕ → ℝ)
    (hf : Tendsto f' atTop (𝓝 (Real.log 2))) :
    Filter.liminf (fun k => |f' k - shrinkerPotential 0|) atTop ≥ 1 - Real.log 2 := by
  have hlog : Real.log 2 < 1 := log_two_lt_one
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hconv : Tendsto (fun k => |f' k - shrinkerPotential 0|) atTop
      (𝓝 (1 - Real.log 2)) := by
    have h1 : Tendsto (fun k => f' k - shrinkerPotential 0) atTop
        (𝓝 (Real.log 2 - shrinkerPotential 0)) := hf.sub tendsto_const_nhds
    have h1' : Real.log 2 - shrinkerPotential 0 = Real.log 2 - 1 := by
      rw [shrinkerPotential_central]
    rw [h1'] at h1
    have h2 : Tendsto (fun k => |f' k - shrinkerPotential 0|) atTop
        (𝓝 |Real.log 2 - 1|) := h1.abs
    have h3 : |Real.log 2 - 1| = 1 - Real.log 2 := by
      rw [abs_of_nonpos (le_of_lt (by linarith))]
      ring
    simpa [h3] using h2
  have hcob : IsCoboundedUnder (fun x1 x2 : ℝ => x2 ≤ x1) atTop
      (fun k => |f' k - shrinkerPotential 0|) := by
    refine ⟨1, ?_⟩
    intro a ha
    rw [Filter.eventually_map] at ha
    have hupper : ∀ᶠ k in atTop, |f' k - shrinkerPotential 0| ≤ 1 := by
      exact (tendsto_order.1 hconv).2 1 (by linarith) |>.mono fun k hk => hk.le
    obtain ⟨k, hk1, hk2⟩ := (ha.and hupper).exists
    exact hk1.trans hk2
  apply le_of_forall_lt
  intro y hy
  have hgap : 0 < (1 - Real.log 2 - y) / 2 := by linarith
  have hy' : ∀ᶠ k in atTop, y + (1 - Real.log 2 - y) / 2 <
      |f' k - shrinkerPotential 0| :=
    (tendsto_order.1 hconv).1 (y + (1 - Real.log 2 - y) / 2) (by linarith)
  have hle : y + (1 - Real.log 2 - y) / 2 ≤
      Filter.liminf (fun k => |f' k - shrinkerPotential 0|) atTop :=
    le_liminf_of_le hcob (by filter_upwards [hy'] with k hk; exact hk.le)
  linarith

/-- A sequence whose central value tends to `log 2` cannot have `|f' - f₀(0)|` tending to
zero, because the liminf is at least `1 - log 2 > 0`. -/
lemma not_tendsto_abs_sub_central (f' : ℕ → ℝ)
    (hf : Tendsto f' atTop (𝓝 (Real.log 2))) :
    ¬ Tendsto (fun k => |f' k - shrinkerPotential 0|) atTop (𝓝 0) := by
  intro h0
  have hlim : Filter.liminf (fun k => |f' k - shrinkerPotential 0|) atTop = 0 :=
    h0.liminf_eq
  have hge := liminf_abs_sub_central_ge f' hf
  have hpos : 0 < 1 - Real.log 2 := by
    have h := log_two_lt_one
    linarith
  linarith

/-- Function-level form of the discrepancy statement: for a sequence of functions
`f' k : ℝ → ℝ` whose central values tend to `log 2`, the pointwise inequality holds at every
axial coordinate, and the central liminf/failure-of-vanishing/`Θ`-shift conclusions hold. -/
theorem splitting_normalization_discrepancy_functions
    (f' : ℕ → ℝ → ℝ)
    (hf : Tendsto (fun k => f' k 0) atTop (𝓝 (Real.log 2))) :
    (∀ u₁ : ℝ, 1 ≤ shrinkerPotential u₁) ∧
      (∀ (u₁ : ℝ) (k : ℕ),
        |f' k u₁ - shrinkerPotential u₁| ≥ shrinkerPotential u₁ - f' k u₁) ∧
      (Filter.liminf (fun k => |f' k 0 - shrinkerPotential 0|) atTop ≥
        1 - Real.log 2) ∧
      (¬ Tendsto (fun k => |f' k 0 - shrinkerPotential 0|) atTop (𝓝 0)) ∧
      (Tendsto (fun k => |f' k 0 - (shrinkerPotential 0 + modelEntropy)|) atTop (𝓝 0)) := by
  refine ⟨one_le_shrinkerPotential, ?_, liminf_abs_sub_central_ge _ hf,
    not_tendsto_abs_sub_central _ hf, ?_⟩
  · intro u₁ k
    exact le_abs_self (shrinkerPotential u₁ - f' k u₁) |>.trans_eq (by
      rw [abs_sub_comm])
  · have hconst : (fun k => |f' k 0 - (shrinkerPotential 0 + modelEntropy)|) =
        (fun k => |f' k 0 - Real.log 2|) := by
      rw [shrinkerPotential_add_entropy]
    rw [hconst]
    have hsub : Tendsto (fun k => f' k 0 - Real.log 2) atTop
        (𝓝 (Real.log 2 - Real.log 2)) :=
      hf.sub tendsto_const_nhds
    simpa using hsub.abs

/-- The normalization-discrepancy check of Appendix E. -/
theorem splitting_normalization_discrepancy :
    SplittingNormalizationDiscrepancyStatement := by
  refine ⟨?_, ?_, shrinkerPotential_add_entropy⟩
  · have h := log_two_lt_one
    linarith
  · intro f' hf
    exact splitting_normalization_discrepancy_functions f' hf

end GenericTypeI

end
