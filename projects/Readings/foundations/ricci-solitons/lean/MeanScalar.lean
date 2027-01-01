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

end

/-!
# A weighted scalar test on steady solitons

This file uses Qin's potential f, the negative of the outward potential V.
The interpolation coefficient may vary with elapsed time. The pointwise
calculation needs no completeness or global heat construction.
-/

noncomputable section

open Bundle Filter Manifold Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.SteadyHeat

open Connection Curvature Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- Square of the interpolation between elapsed time and outward potential increase. -/
def weight (f : C^∞⟮I, M; ℝ⟯) (v a s : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => (s + a * (v - f x - s)) ^ 2,
    (contMDiff_const.add
      (contMDiff_const.mul ((contMDiff_const.sub f.contMDiff).sub contMDiff_const))).pow 2⟩

/-- Pointwise scalar test without any estimate of the Ricci tensor at infinity.
With Qin's sign convention take v = f(p). -/
theorem weighted_scalar_source (hs : gradientRicciSoliton (I := I) g f 0)
    (hN : normalized g f) (v s : ℝ) (a : ℝ → ℝ) (ha : DifferentiableAt ℝ a s) (x : M) :
    let X := v - f x - s
    let b := s + a s * X
    let R := metricScalarAt g x
    let W := gradFun (I := I) g f x
    deriv (fun t => (scalar g * weight f v (a t) t) x) s +
      weightedLaplacian (I := I) g f (scalar g * weight f v (a s) s) x =
      2 * b * ((1 + deriv a s * X) * R - 4 * a s * ricciTensor g x W W) -
        2 * b ^ 2 * Tensor0SBundle.normSq0S (I := I) g x 2 (metricRicciAt g x) +
        2 * (a s) ^ 2 * R * (1 - R) := by
  intro X b R W
  let φ (z : ℝ) := (s + a s * (v - z - s)) ^ 2
  have hd (z : ℝ) : HasDerivAt φ (-(2 * a s * (s + a s * (v - z - s)))) z := by
    unfold φ
    have h := (((hasDerivAt_id' z).const_sub v).sub_const s).const_mul (a s)
    convert! (h.const_add s).pow 2 using 1
    ring
  have hdd (z : ℝ) : HasDerivAt (deriv φ) (2 * (a s)^2) z := by
    rw [show deriv φ = fun y => -(2 * a s * (s + a s * (v - y - s))) from
      funext fun y => (hd y).deriv]
    have h := ((((hasDerivAt_id' z).const_sub v).sub_const s).const_mul (a s)).const_add s
    convert! (h.const_mul (2 * a s)).neg using 1
    ring
  have htime := ((((hasDerivAt_id' s).add
    (ha.hasDerivAt.mul ((hasDerivAt_id' s).const_sub (v - f x)))).pow 2).const_mul R).deriv
  have hl := potential_chain hs hN x φ (weight f v (a s) s).contMDiff
    (fun z => (hd z).differentiableAt) (fun z => (hdd z).differentiableAt)
  rw [(hdd _).deriv, (hd _).deriv] at hl
  change weightedLaplacian (I := I) g f (weight f v (a s) s) x = _ at hl
  have hR := gradientRicciSoliton_weightedLaplacian_scalar hs x
  change weightedLaplacian (I := I) g f (scalar g) x = _ at hR
  have hg := gradientRicciSoliton_differential_scalar hs x W
  rw [differential1FormFun_apply_eq_mvfderiv] at hg
  have hi := inner_gradFun g (metricScalarAt g) x W
  change _ = mvfderiv I (metricScalarAt g) x W at hi
  have hp : g.inner x (gradFun (I := I) g (scalar g) x)
      (gradFun (I := I) g (weight f v (a s) s) x) =
      -(2 * a s * b) * (2 * ricciTensor g x W W) := by
    change g.inner x (gradFun g (metricScalarAt g) x) (gradFun g (fun y => φ (f y)) x) = _
    rw [gradFun_comp g (hd _).differentiableAt (f.contMDiff.mdifferentiable (by simp) _),
      map_smul, smul_eq_mul, (hd _).deriv]
    exact congrArg (fun r => -(2 * a s * b) * r) (hi.trans hg)
  rw [weightedLaplacian_mul, hl, hR, hp]
  erw [htime]
  change _ + (R * _ + b ^ 2 * _ + _) = _
  dsimp [b, X, R]
  ring

open DifferentialGeometry.Tensor0SBundle

omit [T2Space M] [I.Boundaryless] in
/-- The tensor product of the metric dual of a tangent vector with itself. -/
def squareDual (g : SmoothRiemannianMetric I M) {x : M} (u : TangentSpace I x) :
    Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2 x :=
  (((continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).symm.toContinuousLinearMap).comp
    ((g.inner x u).smulRight (g.inner x u))).uncurryLeft

omit [T2Space M] [I.Boundaryless] in
theorem squareDual_apply (g : SmoothRiemannianMetric I M) {x : M} (u : TangentSpace I x)
    (v : Fin 2 → TangentSpace I x) :
    squareDual g u v = g.inner x u (v 0) * g.inner x u (v 1) := by
  unfold squareDual
  change ((continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).symm
    ((g.inner x u (v 0)) • (g.inner x u))) (fun i : Fin 1 => v i.succ) = _
  rw [show (fun i : Fin 1 => v i.succ) = fun _ : Fin 1 => v 1 by
    funext i; fin_cases i; rfl]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
theorem contraction {x : M} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basis : Module.Basis Idx ℝ (TangentSpace I x)) (gInv : Idx → Idx → ℝ)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (u : TangentSpace I x) (k : Idx) :
    ∑ i, gInv i k * g.inner x u (basis i) = basis.repr u k := by
  calc
    _ = ∑ i, ∑ j, basis.repr u j * (g.inner x (basis j) (basis i) * gInv i k) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => arg 2; arg 1; rw [← basis.sum_repr u]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, fun j => (hinv j k).2]
      simp
private theorem exchange_pairs {ι : Type*} [Fintype ι] (F : ι → ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
  have h := Finset.sum_comm (s := (Finset.univ : Finset (ι × ι)))
    (t := (Finset.univ : Finset (ι × ι))) (f := fun i j => F i.1 i.2 j.1 j.2)
  simpa only [Fintype.sum_prod_type] using h

omit [T2Space M] [I.Boundaryless] in
/-- Pairing a rank-one tensor against any bilinear form evaluates the form
on its generating vector twice. The proof uses no choice of a unit vector. -/
theorem inner_squareDual {x : M} (g : SmoothRiemannianMetric I M) (u : TangentSpace I x)
    (A : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2 x)
    (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (he : ∀ v w, A (vec2 v w) = B v w) :
    inner0S g x 2 (squareDual g u) A = B u u := by
  classical
  let e := Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x
  let h := fun i j => Tensor.Coordinates.inverseMetricFlatModelInChartComponent
    (I := I) g x i j (extChartAt I x x)
  have hinv : MetricInverseInBasis g x e h :=
    Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center (I := I) g x
  rw [inner0S_two_eq_coord g x e h hinv, exchange_pairs]
  change (∑ k, ∑ l, ∑ i, ∑ j, h i k * h j l * squareDual g u (vec2 (e i) (e j)) *
      A (vec2 (e k) (e l))) = _
  have hf (v w : TangentSpace I x) :
      squareDual g u (vec2 v w) = g.inner x u v * g.inner x u w := by
    rw [squareDual_apply]; rfl
  simp only [hf, he]
  calc
    _ = ∑ k, ∑ l, (e.repr u k * e.repr u l) * B (e k) (e l) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [← contraction e h hinv u k, ← contraction e h hinv u l]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = B (∑ k, e.repr u k • e k) (∑ l, e.repr u l • e l) := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [e.sum_repr]

theorem ricci_squareDual {x : M} (g : SmoothRiemannianMetric I M) (u : TangentSpace I x) :
    inner0S g x 2 (squareDual g u) (metricRicciAt g x) = ricciTensor g x u u := by
  exact inner_squareDual g u _ _ (metricRicciAt_apply_eq_ricciTensor g x)

omit [I.Boundaryless] [T2Space M] in
theorem metric_squareDual {x : M} (g : SmoothRiemannianMetric I M) (u : TangentSpace I x) :
    inner0S g x 2 (squareDual g u) (metricTensor0S g x) = g.inner x u u := by
  exact inner_squareDual g u _ (g.inner x) (fun v w => by rw [metricTensor0S_apply]; rfl)

omit [I.Boundaryless] [T2Space M] in
theorem pair_squareDual {x : M} (g : SmoothRiemannianMetric I M) (u v : TangentSpace I x) :
    inner0S g x 2 (squareDual g u) (squareDual g v) = g.inner x v u ^ 2 := by
  rw [inner_squareDual g u _ ((g.inner x v).smulRight (g.inner x v))
    (fun a b => by rw [squareDual_apply]; rfl)]
  exact (sq _).symm

/-- The three contractions of the tensor selecting the directions to subtract. -/
structure Directions (g : SmoothRiemannianMetric I M) {x : M} (u : TangentSpace I x) (k : ℝ)
    (P : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2 x) : Prop where
  trace : inner0S g x 2 P (metricTensor0S g x) = k * (1 - metricScalarAt g x)
  norm : inner0S g x 2 P P = k * (1 - metricScalarAt g x) ^ 2
  ricci : inner0S g x 2 P (metricRicciAt g x) = k * ricciTensor g x u u

theorem one_direction (hN : normalized g f) (x : M) :
    Directions g (gradFun g f x) 1 (squareDual g (gradFun g f x)) := by
  constructor
  · rw [metric_squareDual, one_mul, eq_sub_of_add_eq' (hN x)]
  · rw [pair_squareDual, one_mul, eq_sub_of_add_eq' (hN x)]
  · rw [ricci_squareDual, one_mul]

/-- The second vector can be the complex rotation of the first. These
algebraic assumptions include the case in which both vectors vanish. -/
theorem two_directions (hN : normalized g f) (x : M) (w : TangentSpace I x)
    (orth : g.inner x (gradFun g f x) w = 0)
    (len : g.inner x w w = g.inner x (gradFun g f x) (gradFun g f x))
    (hr : ricciTensor g x w w = ricciTensor g x (gradFun g f x) (gradFun g f x)) :
    Directions g (gradFun g f x) 2 (squareDual g (gradFun g f x) + squareDual g w) := by
  have huv := (g.symm x w (gradFun g f x)).trans orth
  constructor
  · simp only [inner0S_add_left, metric_squareDual, len, eq_sub_of_add_eq' (hN x)]
    ring
  · simp only [inner0S_add_left, inner0S_add_right, pair_squareDual, len, orth, huv,
      eq_sub_of_add_eq' (hN x)]
    ring
  · simp only [inner0S_add_left, ricci_squareDual, hr]
    ring

omit [T2Space M] [I.Boundaryless] in
theorem complete_square {x : M} (g : SmoothRiemannianMetric I M)
    (A S : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2 x) (b : ℝ) :
    2 * b * inner0S g x 2 S A - 2 * b ^ 2 * normSq0S g x 2 A =
      normSq0S g x 2 S / 2 - 2 * normSq0S g x 2 (b • A - (1 / 2 : ℝ) • S) := by
  simp only [normSq0S_eq_inner, inner0S_sub_left, inner0S_sub_right, inner0S_smul_left,
    inner0S_smul_right, inner0S_comm g x 2 A S]
  ring

theorem directions_norm {x : M} {u : TangentSpace I x} {k : ℝ}
    {P : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2 x}
    (h : Directions g u k P) (d β : ℝ) :
    normSq0S g x 2 (d • metricTensor0S g x - β • P) =
      (Module.finrank ℝ E : ℝ) * d ^ 2 - 2 * d * β * k * (1 - metricScalarAt g x) +
      β ^ 2 * k * (1 - metricScalarAt g x) ^ 2 := by
  have hn := metricTracePair0SAt_metric g x
  unfold metricTracePair0SAt at hn
  simp only [normSq0S_eq_inner, inner0S_sub_left, inner0S_sub_right, inner0S_smul_left,
    inner0S_smul_right, inner0S_comm g x 2 (metricTensor0S g x) P, h.trace, h.norm, hn]
  ring

/-- The steady scalar source with the nonnegative square retained. The
coefficient a may vary in time. Only its value at the current time must
equal k times β divided by four. -/
theorem heat_square (hs : gradientRicciSoliton (I := I) g f 0)
    (hN : normalized g f) (v s : ℝ) (a : ℝ → ℝ) (ha : DifferentiableAt ℝ a s) (x : M)
    {P : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2 x}
    {k : ℝ} (hp : Directions g (gradFun g f x) k P)
    (β : ℝ) (coef : 4 * a s = k * β) :
    let X := v - f x - s
    let b := s + a s * X
    let R := metricScalarAt g x
    let S := (1 + deriv a s * X) • metricTensor0S g x - β • P
    deriv (fun t => (scalar g * weight f v (a t) t) x) s +
      weightedLaplacian (I := I) g f (scalar g * weight f v (a s) s) x =
      normSq0S g x 2 S / 2 + 2 * (a s) ^ 2 * R * (1 - R) -
        2 * normSq0S g x 2 (b • metricRicciAt g x - (1 / 2 : ℝ) • S) := by
  intro X b R S
  have h := complete_square g (metricRicciAt g x) S b
  have hc : inner0S g x 2 S (metricRicciAt g x) =
      (1 + deriv a s * X) * R - 4 * a s * ricciTensor g x (gradFun g f x) (gradFun g f x) := by
    dsimp only [S, R]
    rw [inner0S_sub_left, inner0S_smul_left, inner0S_smul_left, hp.ricci, coef,
      metricScalarAt_def, metricTracePair0SAt]
    ring
  rw [hc] at h
  rw [weighted_scalar_source hs hN v s a ha x]
  linear_combination h

/-- The upper bound for the terms left after completing the square. We
retain the centered linear term and the mixed scalar term separately. -/
theorem remainder_bound (n Y : ℝ) {k β R : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 4)
    (hr : 0 ≤ R) (hr' : R ≤ 1) :
    (n * (1 + Y) ^ 2 - 2 * (1 + Y) * β * k * (1 - R) +
      β ^ 2 * k * (1 - R) ^ 2) / 2 + 2 * (k * β / 4) ^ 2 * R * (1 - R) ≤
      (n - k) / 2 + k / 2 * ((1 - β) ^ 2 + R) +
        (n - k * β) * Y + k * β * Y * R + n / 2 * Y ^ 2 := by
  have h : 0 ≤ k / 2 * R * ((1 - β) ^ 2 + β ^ 2 * (1 - k / 4) * (1 - R)) := by
    have h₁ : 0 ≤ 1 - k / 4 := by linarith
    have h₂ : 0 ≤ 1 - R := sub_nonneg.mpr hr'
    positivity
  linarith only [h]

/-- The pointwise estimate to be integrated, with the squared discrepancy
still present. Completeness supplies the scalar lower bound. -/
theorem source_bound [SigmaCompactSpace M] (hc : RiemannianMetricComplete (I := I) g)
    (hs : gradientRicciSoliton (I := I) g f 0) (hN : normalized g f)
    (v s : ℝ) (a : ℝ → ℝ) (ha : DifferentiableAt ℝ a s) (x : M)
    {P : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2 x}
    {k : ℝ} (hp : Directions g (gradFun g f x) k P) (hk : 0 ≤ k) (hk' : k ≤ 4)
    (β : ℝ) (coef : 4 * a s = k * β) :
    let X := v - f x - s
    let b := s + a s * X
    let Y := deriv a s * X
    let R := metricScalarAt g x
    let n := (Module.finrank ℝ E : ℝ)
    let S := (1 + Y) • metricTensor0S g x - β • P
    deriv (fun t => (scalar g * weight f v (a t) t) x) s +
      weightedLaplacian (I := I) g f (scalar g * weight f v (a s) s) x +
      2 * normSq0S g x 2 (b • metricRicciAt g x - (1 / 2 : ℝ) • S) ≤
      (n - k) / 2 + k / 2 * ((1 - β) ^ 2 + R) +
        (n - k * β) * Y + k * β * Y * R + n / 2 * Y ^ 2 := by
  intro X b Y R n S
  have hr : 0 ≤ R := by
    simpa [R] using gradientRicciSoliton_scalar_lower_bound g f 0 hc hs x
  have hu : R ≤ 1 := by
    have h : 0 ≤ g.inner x (gradFun g f x) (gradFun g f x) :=
      normGradSqFun_nonneg (I := I) g (f : M → ℝ) x
    dsimp [R]
    linarith only [h, hN x]
  have h := heat_square hs hN v s a ha x hp β coef
  change _ = normSq0S g x 2 S / 2 + 2 * (a s) ^ 2 * R * (1 - R) -
    2 * normSq0S g x 2 (b • metricRicciAt g x - (1 / 2 : ℝ) • S) at h
  rw [h, sub_add_cancel, show a s = k * β / 4 by linarith only [coef]]
  unfold S
  rw [directions_norm hp]
  exact remainder_bound n Y hk hk' hr hu

end DifferentialGeometry.Geometry.SteadyHeat
