/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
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

section

/-!
# Heat averages and separation of open sets

Only the algebra, topology and large-time argument are used here.
-/

set_option autoImplicit false

open Filter Topology Set BoundedContinuousFunction

namespace RicciFlow

variable {M : Type*} [TopologicalSpace M]

private theorem half_maximum {v : BoundedContinuousFunction M ℝ} (hv : v ≠ 0) (hp : ∀ x, 0 ≤ v x) :
    ∃ x, ‖v‖ / 2 < v x := by
  by_contra! hn
  have hh := (BoundedContinuousFunction.norm_le (f := v)
    (half_pos (norm_pos_iff.mpr hv)).le).2 fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp x)]
      exact hn x
  exact (half_lt_self (norm_pos_iff.mpr hv)).not_ge hh

/-- A contraction by averaging cannot keep two disjoint nonnegative tests
above their original values if it loses dependence on the initial point. -/
theorem no_disjoint_heat_tests (P : ℝ → M → (BoundedContinuousFunction M ℝ) →L[ℝ] ℝ)
    (contract : ∀ t x v, P t x v ≤ ‖v‖)
    {f g : BoundedContinuousFunction M ℝ} (hf : f ≠ 0) (hg : g ≠ 0)
    (hfp : ∀ x, 0 ≤ f x) (hgp : ∀ x, 0 ≤ g x)
    (disj : ∀ x, f x = 0 ∨ g x = 0)
    (keepf : ∀ t x, f x ≤ P t x f) (keepg : ∀ t x, g x ≤ P t x g)
    (mix : ∀ x y, Tendsto (fun t => P t x f - P t y f) atTop (𝓝 0)) : False := by
  obtain ⟨x, hx⟩ := half_maximum hf hfp
  obtain ⟨y, hy⟩ := half_maximum hg hgp
  have ng := norm_pos_iff.mpr hg
  have nf := norm_pos_iff.mpr hf
  have bound : ‖‖g‖ • f + ‖f‖ • g‖ ≤ ‖f‖ * ‖g‖ := by
    refine (BoundedContinuousFunction.norm_le (mul_nonneg nf.le ng.le)).2 fun z => ?_
    rcases disj z with h|h
    · simpa [h, norm_smul, Real.norm_of_nonneg nf.le] using
        mul_le_mul_of_nonneg_left (g.norm_coe_le_norm z) nf.le
    · simpa [h, norm_smul, Real.norm_of_nonneg ng.le, mul_comm] using
        mul_le_mul_of_nonneg_left (f.norm_coe_le_norm z) ng.le
  obtain ⟨t, ht⟩ := ((mix x y).eventually
    (gt_mem_nhds (sub_pos.mpr hx))).exists
  have hc := (contract t y _).trans bound
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hc
  have hu : ‖f‖ / 2 < P t y f := by
    change P t x f - P t y f < f x - ‖f‖ / 2 at ht
    linarith [keepf t x]
  have hv := hy.trans_le (keepg t y)
  linarith [mul_lt_mul_of_pos_left hu ng, mul_lt_mul_of_pos_left hv nf]

/-- Existence of an increasing test in every relatively clopen nonempty part
of an open set forces the set to be preconnected. -/
theorem preconnected_of_heat_tests (P : ℝ → M → (BoundedContinuousFunction M ℝ) →L[ℝ] ℝ)
    (contract : ∀ t x v, P t x v ≤ ‖v‖)
    {s : Set M} (hs : IsOpen s)
    (test : ∀ a : Set M, a ⊆ s → IsOpen a → IsOpen (s \ a) → a.Nonempty →
      ∃ f : BoundedContinuousFunction M ℝ, f ≠ 0 ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, x ∉ a → f x = 0) ∧
      (∀ t x, f x ≤ P t x f) ∧
      ∀ x y, Tendsto (fun t => P t x f - P t y f) atTop (𝓝 0)) :
    IsPreconnected s := by
  intro u v hu hv huv hsu hsv
  by_contra h
  have he : s \ (s ∩ u) = s ∩ v := by
    ext x
    constructor
    · rintro ⟨xs, no⟩
      exact ⟨xs, (huv xs).resolve_left fun xu => no ⟨xs, xu⟩⟩
    · rintro ⟨xs, xv⟩
      exact ⟨xs, fun a => h ⟨x, xs, a.2, xv⟩⟩
  have he' : s \ (s ∩ v) = s ∩ u := by
    ext x
    constructor
    · rintro ⟨xs, no⟩
      exact ⟨xs, (huv xs).resolve_right fun xv => no ⟨xs, xv⟩⟩
    · rintro ⟨xs, xu⟩
      exact ⟨xs, fun b => h ⟨x, xs, xu, b.2⟩⟩
  obtain ⟨f, hf, hfp, hfa, hx, hm⟩ := test _ inter_subset_left (hs.inter hu)
    (by rw [he]; exact hs.inter hv) hsu
  obtain ⟨g, hg, hgp, hga, hy, _⟩ := test _ inter_subset_left (hs.inter hv)
    (by rw [he']; exact hs.inter hu) hsv
  refine no_disjoint_heat_tests P contract hf hg hfp hgp ?_ hx hy hm
  intro x
  by_cases hxu : x ∈ s ∩ u
  · exact Or.inr (hga x fun hxv => h ⟨x, hxu.1, hxu.2, hxv.2⟩)
  · exact Or.inl (hfa x hxu)

end RicciFlow

end

/-!
# A smooth cutoff for the steady drift operator

The scalar parameter R in the source is in [0, 1].
-/

set_option autoImplicit false

noncomputable section
open Filter Set Topology
open scoped ContDiff

namespace RicciFlow.HighRegion

/-- A smooth convex cutoff on the part of the real line below one. -/
def bump (z : ℝ) : ℝ := expNegInvGlue (z / 2)

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  (show ContDiff ℝ ∞ expNegInvGlue from expNegInvGlue.contDiff).comp
    (contDiff_id.div_const 2)

theorem bump_increasing (z : ℝ) : 0 ≤ deriv bump z := by
  have h : Monotone bump :=
    fun _ _ he => expNegInvGlue.monotone (div_le_div_of_nonneg_right he (by norm_num))
  exact h.deriv_nonneg

private theorem bump_flat {z : ℝ} (hz : z ≤ 0) :
    deriv bump z = 0 ∧ deriv (deriv bump) z = 0 := by
  have hb : bump z = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  have hmin : IsLocalMin bump z :=
    Eventually.of_forall fun _ => hb ▸ expNegInvGlue.nonneg _
  have hd := hmin.deriv_eq_zero
  have hmin' : IsLocalMin (deriv bump) z :=
    Eventually.of_forall fun y => hd ▸ bump_increasing y
  exact ⟨hd, hmin'.deriv_eq_zero⟩

private theorem bump_slope {z : ℝ} (hz : 0 < z) :
    HasDerivAt bump (2 * bump z / z ^ 2) z := by
  have hh := (((hasDerivAt_id' z).div_const 2).inv (by positivity)).neg.exp
  have he : bump =ᶠ[𝓝 z] (fun r : ℝ => Real.exp (-(r / 2)⁻¹)) := by
    filter_upwards [lt_mem_nhds hz] with r hr
    simp only [bump, expNegInvGlue, ite_eq_right (not_le.mpr (half_pos hr))]
  convert! hh.congr_of_eventuallyEq he using 1
  rw [he.eq_of_nhds]
  simp only [Pi.neg_apply, Pi.inv_apply]
  field_simp

theorem bump_curvature (z : ℝ) (hz : z ≤ 1) : 0 ≤ deriv (deriv bump) z := by
  rcases le_or_gt z 0 with h|h
  · exact (bump_flat h).2.ge
  have he : deriv bump =ᶠ[𝓝 z] fun r => 2 * bump r / r ^ 2 := by
    filter_upwards [lt_mem_nhds h] with r hr using (bump_slope hr).deriv
  have hh := ((bump_slope h).const_mul 2).div ((hasDerivAt_id' z).pow 2)
    (pow_ne_zero 2 h.ne')
  have hd : deriv (deriv bump) z = 4 * (1 - z) * bump z / z ^ 4 := by
    rw [he.deriv_eq]
    erw [hh.deriv]
    norm_num [Pi.pow_apply]
    field_simp
    ring
  rw [hd]
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hz))
    (expNegInvGlue.nonneg _)) (by positivity)

/-- The inward potential argument is u = f, with the barrier supported in f < c. -/
def barrier (c u : ℝ) : ℝ := bump (1 - Real.exp (u - c))

theorem barrier_smooth (c : ℝ) : ContDiff ℝ ∞ (barrier c) :=
  bump_smooth.comp (contDiff_const.sub (contDiff_id.sub contDiff_const).exp)

private theorem barrier_deriv (c u : ℝ) :
    HasDerivAt (barrier c) (deriv bump (1 - Real.exp (u - c)) * (-Real.exp (u - c))) u := by
  have h : HasDerivAt (fun y : ℝ => 1 - Real.exp (y - c)) (-Real.exp (u - c)) u := by
    simpa using (((hasDerivAt_id' u).sub_const c).exp.const_sub (1 : ℝ))
  exact ((bump_smooth.differentiable (by simp) _).hasDerivAt.comp u h)

/-- The two terms in the scalar source, before using the soliton equation. -/
theorem barrier_source (c u R : ℝ) :
    -deriv (barrier c) u + deriv (deriv (barrier c)) u * (1 - R) =
      deriv bump (1 - Real.exp (u - c)) * Real.exp (u - c) * R +
        deriv (deriv bump) (1 - Real.exp (u - c)) * Real.exp (u - c) ^ 2 * (1 - R) := by
  have hp : HasDerivAt (fun y : ℝ => Real.exp (y - c)) (Real.exp (u - c)) u := by
    simpa using ((hasDerivAt_id' u).sub_const c).exp
  have diff := (contDiff_infty_iff_deriv.mp bump_smooth).2.differentiable (by simp)
  have hd := (((diff _).hasDerivAt.comp u (hp.const_sub 1)).mul hp.neg)
  have he : deriv (barrier c) = (fun r => deriv bump (1 - Real.exp (r - c)) *
      (-Real.exp (r - c))) := funext fun r => (barrier_deriv c r).deriv
  rw [he]
  change _ + deriv (((deriv bump) ∘ (fun r : ℝ => 1 - Real.exp (r - c))) *
    (fun r => -Real.exp (r - c))) u * _ = _
  erw [hd.deriv]
  simp only [Function.comp_apply, Pi.neg_apply]
  ring
/-- A uniform bound includes the transition through z = 0. -/
theorem barrier_source_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c u R : ℝ, R ∈ Icc (0 : ℝ) 1 →
      -deriv (barrier c) u + deriv (deriv (barrier c)) u * (1 - R) ∈ Icc 0 C := by
  have hd := (contDiff_infty_iff_deriv.mp bump_smooth).2
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hd.continuous_deriv (by simp)).continuousOn
  have hC : 0 ≤ A + B :=
    add_nonneg ((norm_nonneg _).trans (hA 1 (by simp))) ((norm_nonneg _).trans (hB 1 (by simp)))
  refine ⟨A + B, hC, ?_⟩
  rintro c u R ⟨hr, hr'⟩
  rw [barrier_source]
  set q := Real.exp (u - c) with hq
  have hp : 0 < q := Real.exp_pos _
  by_cases h : 1 - q ≤ 0
  · rw [(bump_flat h).1, (bump_flat h).2]
    simpa using hC
  have hm : 1 - q ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hd1 := bump_increasing (1 - q)
  have hd2 := bump_curvature _ hm.2
  have hu : q ≤ 1 := by linarith
  have hv := sub_nonneg.mpr hr'
  refine ⟨by positivity, add_le_add ?_ ?_⟩
  · apply le_trans _ ((le_abs_self _).trans (hA _ hm))
    exact (mul_le_of_le_one_right (by positivity) hr').trans
      (mul_le_of_le_one_right hd1 hu)
  · apply le_trans _ ((le_abs_self _).trans (hB _ hm))
    exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ hr)).trans
      (mul_le_of_le_one_right hd2 (pow_le_one₀ hp.le hu))

theorem barrier_pos {c u : ℝ} (hu : u < c) : 0 < barrier c u :=
  expNegInvGlue.pos_of_pos (half_pos (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (sub_neg.mpr hu))))

theorem barrier_zero {c u : ℝ} (hu : c ≤ u) : barrier c u = 0 :=
  expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hu))) (by norm_num))

theorem barrier_bounds (c u : ℝ) : barrier c u ∈ Icc (0 : ℝ) 1 := by
  refine ⟨expNegInvGlue.nonneg _, ?_⟩
  unfold barrier bump expNegInvGlue
  split
  · norm_num
  · rename_i h
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (le_of_not_ge h)))

end RicciFlow.HighRegion

end

/-!
# High regions of a normalized steady gradient soliton

Nonemptiness and construction of smooth tests are geometric results.
Connectedness also requires the three stated heat hypotheses.
-/

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.SteadyHeat

open Connection Curvature Operator Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

variable {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- The value of the weighted Laplacian only depends on the germ of its argument. -/
theorem weighted_congr (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    {w v : C^∞⟮I, M; ℝ⟯} {x : M} (h : (w : M → ℝ) =ᶠ[𝓝 x] (v : M → ℝ)) :
    weightedLaplacian (I := I) g f w x = weightedLaplacian (I := I) g f v x := by
  have hl := laplacian_congr_of_eventuallyEq (LeviCivita g) g
    (w.contMDiff x) (v.contMDiff x) h
  rw [laplacian_levi_eq g w.contMDiff x, laplacian_levi_eq g v.contMDiff x] at hl
  have hd := Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) h
  have he : gradFun (I := I) g w x = gradFun (I := I) g v x := by
    unfold gradFun
    rw [hd, h.eq_of_nhds]
    rfl
  rw [weightedLaplacian_apply, weightedLaplacian_apply, he]
  exact congrArg (fun a => a - _) hl

variable [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- With the normalization R + |df|² = 1, Qin's inward potential f has no
lower bound. We apply the weighted Omori–Yau theorem to f itself. -/
theorem sublevel_nonempty [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
    (hc : RiemannianMetricComplete (I := I) g)
    (hs : gradientRicciSoliton (I := I) g f 0) (hN : normalized g f) (c : ℝ) :
    {x : M | f x < c}.Nonempty := by
  obtain ⟨o⟩ := (inferInstance : Nonempty M)
  by_contra h
  have lower : ∃ m : ℝ, ∀ x, m ≤ f x :=
    ⟨c, fun x => le_of_not_gt (fun hx => h ⟨x, hx⟩)⟩
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : CompleteSpace M := hc.complete
  let _ : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  let _ : ProperSpace M := HopfRinow.properSpace_riemMetric
    (I := I) (M := M) hc.complete g (fun y v =>
      tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v)
  obtain ⟨A, B, ha, hb, supports⟩ :=
    gradientRicciSoliton_exists_weightedLogDistanceUpperSupport g f 0 hc hs o
  let ψ (x : M) := Real.log (1 + dist o x ^ 2)
  have d (x : M) : (riemannianEDistOf (I := I) g o x).toReal = dist o x :=
    (HopfRinow.riemMetric_dist_eq (I := I) (M := M) o x).symm
  simp only [d] at supports
  have hψ : Continuous ψ := by
    unfold ψ
    exact (continuous_const.add ((continuous_const.dist continuous_id).pow 2)).log
      (fun y => by change 1 + dist o y ^ 2 ≠ 0; positivity)
  have hpos (x : M) : 0 ≤ ψ x :=
    Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  have htop : Tendsto ψ (cocompact M) atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    apply tendsto_atTop_mono (f := fun x : M => dist o x)
    · intro x
      change dist o x ≤ 1 + dist o x ^ 2
      nlinarith [sq_nonneg (dist o x - 1)]
    · exact tendsto_dist_left_cocompact_atTop o
  have e : 0 < 1 / (B + 1) := by positivity
  obtain ⟨x, _, _, hL⟩ :=
    weightedOmoriYau_of_upperSupports g f f ψ hψ hpos htop lower ha hb e supports o
  rw [gradientRicciSoliton_weightedLaplacian_potential (C := 1) hs
    (fun y => by simpa using hN y)] at hL
  have hB : 0 < B + 1 := by positivity
  field_simp at hL
  linarith

open RicciFlow.HighRegion

/-- The barrier as a smooth function on the actual steady manifold. -/
def highTest (f : C^∞⟮I, M; ℝ⟯) (c : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => barrier c (f x), (barrier_smooth c).contMDiff.comp f.contMDiff⟩

omit [SigmaCompactSpace M] in
/-- The source vanishes wherever the scalar profile has already become flat. -/
theorem highTest_source (hs : gradientRicciSoliton (I := I) g f 0)
    (hN : normalized g f) (c : ℝ) (x : M) :
    weightedLaplacian (I := I) g f (highTest f c) x =
      let q := Real.exp (f x - c)
      let R := metricScalarAt g x
      deriv bump (1 - q) * q * R + deriv (deriv bump) (1 - q) * q ^ 2 * (1 - R) := by
  have diff := contDiff_infty_iff_deriv.mp (barrier_smooth c)
  exact (potential_chain hs hN x (barrier c) (highTest f c).contMDiff diff.1
    (diff.2.differentiable (by simp))).trans (barrier_source c (f x) _)

/-- Both source bounds are independent of the cutoff height. -/
theorem highTest_bounded (hc : RiemannianMetricComplete (I := I) g)
    (hs : gradientRicciSoliton (I := I) g f 0) (hN : normalized g f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, ∀ x : M,
      weightedLaplacian (I := I) g f (highTest f c) x ∈ Icc 0 C := by
  obtain ⟨C, hp, hC⟩ := barrier_source_bounded
  refine ⟨C, hp, fun c x => ?_⟩
  have hr : 0 ≤ metricScalarAt g x := by
    simpa using gradientRicciSoliton_scalar_lower_bound g f 0 hc hs x
  have hr' : metricScalarAt g x ≤ 1 :=
    (le_add_of_nonneg_right (metric_inner_self_nonneg g x _)).trans (hN x).le
  rw [highTest_source hs hN]
  have h := hC c (f x) _ ⟨hr, hr'⟩
  rw [barrier_source] at h
  exact h

/-- For any nonempty relatively clopen part of {f < c}, construct a bounded
smooth nonnegative function, zero off the part, with bounded nonnegative
drift Laplacian. The lower cutoff b provides a collar at the level c. -/
theorem sublevel_test (hc : RiemannianMetricComplete (I := I) g)
    (hs : gradientRicciSoliton (I := I) g f 0) (hN : normalized g f)
    {c : ℝ} {a : Set M} (ha : a ⊆ {x | f x < c}) (ho : IsOpen a)
    (hp : IsOpen ({x | f x < c} \ a)) (hne : a.Nonempty) :
    ∃ w : C^∞⟮I, M; ℝ⟯, (∃ x, 0 < w x) ∧ (∀ x, w x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, x ∉ a → w x = 0) ∧
      ∃ C : ℝ, ∀ x, weightedLaplacian (I := I) g f w x ∈ Icc 0 C := by
  classical
  obtain ⟨p, hpa⟩ := hne
  obtain ⟨b, hpb, hbc⟩ := exists_between (show f p < c from ha hpa)
  let v := highTest f b
  let u := a.indicator (v : M → ℝ)
  have inside {x} (hx : x ∈ a) : u =ᶠ[𝓝 x] (v : M → ℝ) := by
    filter_upwards [ho.mem_nhds hx] with y hy using Set.indicator_of_mem hy _
  have outside {x} (hx : x ∉ a) : u =ᶠ[𝓝 x] (fun _ : M => (0 : ℝ)) := by
    by_cases h : f x < c
    · filter_upwards [hp.mem_nhds ⟨h, hx⟩] with y hy using Set.indicator_of_notMem hy.2 _
    have hbx := hbc.trans_le (le_of_not_gt h)
    filter_upwards [f.contMDiff.continuous.continuousAt (lt_mem_nhds hbx)] with y hy
    by_cases hya : y ∈ a
    · exact (Set.indicator_of_mem hya _).trans (barrier_zero (le_of_lt hy))
    · exact Set.indicator_of_notMem hya _
  let z : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const 0
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u := by
    intro x
    by_cases hx : x ∈ a
    · exact (v.contMDiff x).congr_of_eventuallyEq (inside hx)
    · exact (z.contMDiff x).congr_of_eventuallyEq (outside hx)
  let w : C^∞⟮I, M; ℝ⟯ := ⟨u, hu⟩
  have hw {x} (hx : x ∈ a) : w x = barrier b (f x) := (inside hx).eq_of_nhds
  have off : ∀ x, x ∉ a → w x = 0 := fun _ hx => (outside hx).eq_of_nhds
  refine ⟨w, ⟨p, by rw [hw hpa]; exact barrier_pos hpb⟩, ?_, off, ?_⟩
  · intro x
    by_cases hx : x ∈ a
    · rw [hw hx]
      exact barrier_bounds _ _
    · simp [off _ hx]
  obtain ⟨C, hC, hupper⟩ := highTest_bounded hc hs hN
  refine ⟨C, fun x => ?_⟩
  by_cases hx : x ∈ a
  · rw [weighted_congr g f (w := w) (v := v) (inside hx)]
    exact hupper _ _
  · rw [weighted_congr g f (w := w) (v := z) (outside hx)]
    simpa only [z, weightedLaplacian_const, mem_Icc, le_refl, true_and] using hC

/-- Connectedness of every strict superlevel of V = -f. The analytic hypotheses
are contraction, subharmonic comparison, and forgetting the starting point.
Time on the heat operators can be extended to negative t by the identity. -/
theorem high_region_connected [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
    (hc : RiemannianMetricComplete (I := I) g)
    (hs : gradientRicciSoliton (I := I) g f 0) (hN : normalized g f)
    (P : ℝ → M → (BoundedContinuousFunction M ℝ) →L[ℝ] ℝ)
    (contract : ∀ t x v, P t x v ≤ ‖v‖)
    (compare : ∀ (w : C^∞⟮I, M; ℝ⟯) (v : BoundedContinuousFunction M ℝ), (∀ x, w x = v x) →
      (∃ C : ℝ, ∀ x, weightedLaplacian (I := I) g f w x ∈ Icc 0 C) →
      ∀ t x, v x ≤ P t x v)
    (forget : ∀ (w : C^∞⟮I, M; ℝ⟯) (v : BoundedContinuousFunction M ℝ), (∀ x, w x = v x) →
      ∀ x y, Tendsto (fun t => P t x v - P t y v) atTop (𝓝 0))
    (S : ℝ) : IsConnected {x | S < -f x} := by
  have he : {x | S < -f x} = {x | f x < -S} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [he]
  refine ⟨sublevel_nonempty hc hs hN _, RicciFlow.preconnected_of_heat_tests P contract
    (isOpen_lt f.contMDiff.continuous continuous_const) ?_⟩
  intro a ha ho hp hne
  obtain ⟨w, ⟨p, hw⟩, bound, off, lap⟩ := sublevel_test hc hs hN ha ho hp hne
  let v := BoundedContinuousFunction.mkOfBound (⟨w, w.contMDiff.continuous⟩ : C(M, ℝ)) 1
    (by
      intro x y
      change dist (w x) (w y) ≤ 1
      rw [Real.dist_eq, abs_le]
      obtain ⟨hx, hx'⟩ := bound x
      obtain ⟨hy, hy'⟩ := bound y
      constructor <;> linarith)
  have hwv : ∀ x, w x = v x := fun _ => rfl
  refine ⟨v, ?_, fun x => (bound x).1, off, compare w v hwv lap, forget w v hwv⟩
  intro h
  rw [hwv, h] at hw
  exact (lt_irrefl (0 : ℝ)) hw

end DifferentialGeometry.Geometry.SteadyHeat

end
