/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Operator.WeightedLaplacian
import DifferentialGeometry.Geometry.Metric.RicciSoliton.ScalarLowerBound

/-!
# Composition for the weighted Laplacian

The real outer function need only be regular near the test value.
This accommodates a pole outside the range of a curvature function.
-/

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Scalar chain rule for the drift Laplacian. Smoothness of the composite is
supplied separately because the left-hand side uses a bundled smooth function. -/
theorem weightedLaplacian_comp_at
    (g : SmoothRiemannianMetric I M) (f u : C^∞⟮I, M; Real⟯) (x : M)
    (φ : Real → Real)
    (hcomp : ContMDiff I 𝓘(Real, Real) ∞ (fun y : M => φ (u y)))
    (hφ : ∀ᶠ z in 𝓝 (u x), DifferentiableAt Real φ z)
    (hφ' : DifferentiableAt Real (deriv φ) (u x)) :
    weightedLaplacian (I := I) g f ⟨_, hcomp⟩ x =
      deriv φ (u x) * weightedLaplacian (I := I) g f u x +
        deriv (deriv φ) (u x) * g.inner x (gradFun (I := I) g u x)
          (gradFun (I := I) g u x) := by
  have hu : ∀ y : M, MDifferentiableAt I 𝓘(Real, Real) (u : M → Real) y :=
    fun y => (u.contMDiff y).mdifferentiableAt (by simp)
  have hgradu : MDiffAt (T% fun y : M => gradientFun (I := I) g u y) x :=
    (gradientFun_contMDiffAt (I := I) g (u.contMDiff x)).mdifferentiableAt (by simp)
  have h := laplacian_comp_of_eventually_differentiable (I := I)
    (LeviCivita (I := I) g) g hφ hφ' (Filter.Eventually.of_forall hu) hgradu
  have he := gradientFun_comp (I := I) g hφ.self_of_nhds (hu x)
  rw [laplacian_levi_eq (I := I) g hcomp x,
    laplacian_levi_eq (I := I) g u.contMDiff x, Connection.gradient_eq_gradFun] at h
  simp only [Connection.gradient_eq_gradFun] at he
  unfold weightedLaplacian
  change ΔG (I := I) g ⟨_, hcomp⟩ x -
    g.inner x (gradFun (I := I) g f x)
      (gradFun (I := I) g (fun y : M => φ (u y)) x) = _
  change _ = deriv φ (u x) * ΔG (I := I) g u x + _ at h
  erw [h, he]
  simp only [map_smul, smul_eq_mul]
  ring

end DifferentialGeometry.Geometry.Operator

end

/-!
# Heat tests on a steady soliton

For the drift Laplacian of a steady gradient soliton we compute the exact
defect of the reciprocal scalar comparison, including the trace and gradient
terms. We work with Qin's sign for the potential, so the outward potential
in the geometric discussion is its negative. This file concerns pointwise
identities and inequalities. The global heat equation is a separate input.
-/

noncomputable section

open Bundle Filter Manifold Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.SteadyHeat

open Connection Curvature Operator

/-- Scalar comparison at coefficient c, used with c equal to twice time
divided by dimension. -/
def profile (c u : ℝ) : ℝ := u / (1 + c * u)

private theorem profile_deriv {c u : ℝ} (h : 1 + c * u ≠ 0) :
    HasDerivAt (profile c) (1 / (1 + c * u) ^ 2) u := by
  have a : HasDerivAt (fun v : ℝ => 1 + c * v) c u := by
    simpa using ((hasDerivAt_id' u).const_mul c).const_add 1
  unfold profile
  convert! (hasDerivAt_id' u).div a h using 1
  ring

private theorem profile_second {c u : ℝ} (h : 1 + c * u ≠ 0) :
    HasDerivAt (deriv (profile c)) (-(2 * c) / (1 + c * u) ^ 3) u := by
  have a : HasDerivAt (fun v : ℝ => 1 + c * v) c u := by
    simpa using ((hasDerivAt_id' u).const_mul c).const_add 1
  have he : deriv (profile c) =ᶠ[𝓝 u] (fun v => 1 / (1 + c * v) ^ 2) := by
    filter_upwards [a.continuousAt.eventually_ne h] with v hv
    exact (profile_deriv hv).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! (hasDerivAt_const u (1 : ℝ)).div (a.pow 2) (pow_ne_zero 2 h) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- As a function of time the comparison solves the scalar reaction ODE. -/
theorem time_derivative {s n u : ℝ} (hn : 0 < n) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    HasDerivAt (fun t => profile (2 * t / n) u)
      (-(2 * (u ^ 2 / n)) / (1 + (2 * s / n) * u) ^ 2) s := by
  have h : 1 + (2 * s / n) * u ≠ 0 := by positivity
  have a : HasDerivAt (fun t : ℝ => 1 + 2 * t / n * u) (2 / n * u) s := by
    simpa using ((((hasDerivAt_id' s).const_mul 2).div_const n).mul_const u).const_add 1
  unfold profile
  convert! (hasDerivAt_const s u).div a h using 1
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Scalar curvature bundled as a smooth function. -/
def scalar (g : SmoothRiemannianMetric I M) : C^∞⟮I, M; ℝ⟯ :=
  ⟨_, metricScalar_smooth (I := I) (M := M) g⟩

variable {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

omit [NeZero (Module.finrank ℝ E)] in
/-- The pole of the comparison is outside the scalar range. -/
theorem denominator_pos (hc : RiemannianMetricComplete (I := I) g)
    (hs : gradientRicciSoliton (I := I) g f 0) {c : ℝ} (h : 0 ≤ c) (x : M) :
    0 < 1 + c * scalar g x := by
  have hr : 0 ≤ scalar g x := by
    simpa [scalar] using gradientRicciSoliton_scalar_lower_bound g f 0 hc hs x
  positivity

/-- The complete manifold supplies smoothness globally, including at scalar zeros. -/
def comparison (hc : RiemannianMetricComplete (I := I) g)
    (hs : gradientRicciSoliton (I := I) g f 0) {c : ℝ} (h : 0 ≤ c) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨fun y => profile c (scalar g y),
    (scalar g).contMDiff.div₀
      (contMDiff_const.add (contMDiff_const.mul (scalar g).contMDiff))
      (fun y => (denominator_pos hc hs h y).ne')⟩

omit [NeZero (Module.finrank ℝ E)] in
/-- The drift Laplacian of the comparison, with its full gradient correction. -/
theorem comparison_laplacian (hc : RiemannianMetricComplete (I := I) g)
    (hs : gradientRicciSoliton (I := I) g f 0) {c : ℝ} (h : 0 ≤ c) (x : M) :
    weightedLaplacian (I := I) g f (comparison hc hs h) x =
      1 / (1 + c * scalar g x) ^ 2 *
        (-(2 * Tensor0SBundle.normSq0S (I := I) g x 2 (metricRicciAt g x))) +
      (-(2 * c) / (1 + c * scalar g x) ^ 3) *
        g.inner x (gradFun (I := I) g (scalar g) x) (gradFun (I := I) g (scalar g) x) := by
  have hd := (denominator_pos hc hs h x).ne'
  have he : ∀ᶠ z in 𝓝 (scalar g x), DifferentiableAt ℝ (profile c) z := by
    have ha : ContinuousAt (fun v : ℝ => 1 + c * v) (scalar g x) := by fun_prop
    filter_upwards [ha.eventually_ne hd] with v hv
    exact (profile_deriv hv).differentiableAt
  have hl := weightedLaplacian_comp_at g f (scalar g) x (profile c)
    (comparison hc hs h).contMDiff he (profile_second hd).differentiableAt
  have hR := gradientRicciSoliton_weightedLaplacian_scalar hs x
  rw [zero_mul, zero_sub] at hR
  rw [(profile_deriv hd).deriv, (profile_second hd).deriv] at hl
  change weightedLaplacian (I := I) g f (scalar g) x = _ at hR
  rw [hR] at hl
  exact hl

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The scalar trace estimate. As in Qin's proof of the scalar lower bound,
apply the metric trace inequality, here in a coordinate basis. -/
theorem scalar_trace_bound (g : SmoothRiemannianMetric I M) (x : M) :
    metricScalarAt g x ^ 2 / (Module.finrank ℝ E : ℝ) ≤
      Tensor0SBundle.normSq0S (I := I) g x 2 (metricRicciAt g x) := by
  classical
  have hd : (0 : ℝ) < Module.finrank ℝ E := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  rw [div_le_iff₀ hd, mul_comm]
  have h := metricTracePair0SAt_sq_le_card_mul_normSq0S (I := I) g
    (Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x) _
    (Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center
      (I := I) g x) (metricRicciAt g x)
  simp only [Fintype.card_fin] at h
  simpa only [metricScalarAt_def] using h

/-- The time derivative minus the weighted Laplacian has two nonnegative
terms. Here s is elapsed time and n is the manifold dimension. -/
theorem scalar_supersolution
    (hc : RiemannianMetricComplete (I := I) g)
    (hs : gradientRicciSoliton (I := I) g f 0) {s : ℝ} (ht : 0 ≤ s) (x : M) :
    let n : ℝ := Module.finrank ℝ E
    let c := 2 * s / n
    let hc' : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) ht) (Nat.cast_nonneg _)
    weightedLaplacian (I := I) g f (comparison hc hs hc') x ≤
      deriv (fun t => profile (2 * t / n) (scalar g x)) s := by
  intro n c hc'
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  have hr : 0 ≤ scalar g x := by
    simpa [scalar] using gradientRicciSoliton_scalar_lower_bound g f 0 hc hs x
  rw [comparison_laplacian, (time_derivative hn ht hr).deriv]
  have hg : 0 ≤ g.inner x (gradFun (I := I) g (scalar g) x)
      (gradFun (I := I) g (scalar g) x) := by
    by_cases hzero : gradFun (I := I) g (scalar g) x = 0
    · rw [hzero]
      simp
    exact (g.pos _ _ hzero).le
  have den := denominator_pos hc hs hc' x
  apply le_trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)) hg))
  rw [one_div, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact neg_le_neg (mul_le_mul_of_nonneg_left (scalar_trace_bound g x) (by norm_num))

/-- The normalization in the outward potential convention V = -f. -/
def normalized (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  ∀ x : M, metricScalarAt g x +
    g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g f x) = 1

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- For the inward potential the drift contributes minus the first derivative.
The coefficient of the second derivative is one minus scalar curvature. -/
theorem potential_chain (hs : gradientRicciSoliton (I := I) g f 0)
    (hN : normalized g f) (x : M) (φ : ℝ → ℝ)
    (hcomp : ContMDiff I 𝓘(ℝ) ∞ (fun y : M => φ (f y)))
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ)) :
    weightedLaplacian (I := I) g f ⟨_, hcomp⟩ x =
      -deriv φ (f x) + deriv (deriv φ) (f x) * (1 - metricScalarAt g x) := by
  have hl := weightedLaplacian_comp_at g f f x φ hcomp
    (Eventually.of_forall hφ) (hφ' _)
  have hp := gradientRicciSoliton_weightedLaplacian_potential (C := 1) hs
    (fun y => by simpa using hN y) x
  have hg := eq_sub_of_add_eq' (hN x)
  rw [hp, hg] at hl
  exact hl.trans (by ring)

/-- Square of the centered potential at elapsed time s. -/
def squareTest (f : C^∞⟮I, M; ℝ⟯) (v s : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun y => (v - f y - s) ^ 2, ((contMDiff_const.sub f.contMDiff).sub contMDiff_const).pow 2⟩

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- The pointwise source in the variance identity. The scalar v can be
chosen to equal the value of f at the heat pole. -/
theorem square_source (hs : gradientRicciSoliton (I := I) g f 0)
    (hN : normalized g f) (v s : ℝ) (x : M) :
    deriv (fun u => squareTest f v u x) s +
      weightedLaplacian (I := I) g f (squareTest f v s) x =
        2 * (1 - metricScalarAt g x) := by
  let φ (z : ℝ) := (v - z - s) ^ 2
  have hd (z : ℝ) : HasDerivAt φ (-(2 * (v - z - s))) z := by
    unfold φ
    convert! (((hasDerivAt_id' z).const_sub v).sub_const s).pow 2 using 1
    ring
  have hd' : deriv φ = fun z => -(2 * (v - z - s)) := funext fun z => (hd z).deriv
  have hdd (z : ℝ) : HasDerivAt (deriv φ) 2 z := by
    rw [hd']
    convert! ((((hasDerivAt_id' z).const_sub v).sub_const s).const_mul 2).neg using 1
    norm_num
  have htime : HasDerivAt (fun u => squareTest f v u x) (-(2 * (v - f x - s))) s := by
    change HasDerivAt (fun u => (v - f x - u) ^ 2) _ s
    convert! ((hasDerivAt_id' s).const_sub (v - f x)).pow 2 using 1
    ring
  have h := potential_chain hs hN x φ (squareTest f v s).contMDiff
    (fun z => (hd z).differentiableAt) (fun z => (hdd z).differentiableAt)
  rw [(hdd _).deriv, (hd _).deriv] at h
  rw [htime.deriv]
  erw [h]
  ring

/-- The positive exponential test, with arbitrary signed parameter a. -/
def expTest (f : C^∞⟮I, M; ℝ⟯) (a v s : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun y => Real.exp (a * (v - f y) + (a + a ^ 2) * s),
    Real.contDiff_exp.contMDiff.comp
      ((contMDiff_const.mul (contMDiff_const.sub f.contMDiff)).add contMDiff_const)⟩

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- Exact heat defect of the exponential test. It is nonnegative wherever
scalar curvature is nonnegative. -/
theorem exponential_defect (hs : gradientRicciSoliton (I := I) g f 0)
    (hN : normalized g f) (a v s : ℝ) (x : M) :
    deriv (fun u => expTest f a v u x) s -
      weightedLaplacian (I := I) g f (expTest f a v s) x =
        a ^ 2 * metricScalarAt g x * expTest f a v s x := by
  let φ (z : ℝ) := Real.exp (a * (v - z) + (a + a ^ 2) * s)
  have hd (z : ℝ) : HasDerivAt φ (-a * φ z) z := by
    unfold φ
    convert! ((((hasDerivAt_id' z).const_sub v).const_mul a).add_const
      ((a + a ^ 2) * s)).exp using 1
    ring
  have hd' : deriv φ = fun z => -a * φ z := funext fun z => (hd z).deriv
  have hdd (z : ℝ) : HasDerivAt (deriv φ) (-a * (-a * φ z)) z := by
    rw [hd']
    exact (hd z).const_mul (-a)
  have htime : HasDerivAt (fun u => expTest f a v u x) ((a + a ^ 2) * φ (f x)) s := by
    change HasDerivAt (fun u => Real.exp (a * (v - f x) + (a + a ^ 2) * u)) _ s
    unfold φ
    convert! (((hasDerivAt_id' s).const_mul (a + a ^ 2)).const_add
      (a * (v - f x))).exp using 1
    ring
  have h := potential_chain hs hN x φ (expTest f a v s).contMDiff
    (fun z => (hd z).differentiableAt) (fun z => (hdd z).differentiableAt)
  rw [(hdd _).deriv, (hd _).deriv] at h
  rw [htime.deriv]
  erw [h]
  change _ = a ^ 2 * metricScalarAt g x * φ (f x)
  ring

end DifferentialGeometry.Geometry.SteadyHeat
