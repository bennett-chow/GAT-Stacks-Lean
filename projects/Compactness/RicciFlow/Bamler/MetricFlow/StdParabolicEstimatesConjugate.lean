/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.CompactBallBackwardMeanValue
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesCompact
import RicciFlow.Geometry.Metric.Family.ClosedSlabLocalExtension
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.CompactBall
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-!
# Lemma 9.15(a) at order zero, interior case `τ = r²`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.15(a)
(`Lem_std_par_est`), for the conjugate heat equation `□* v = (-∂_t - Δ + R) v = 0`, at order
`(m₁, m₂) = (0, 0)` in the interior case `τ = r²`: if `|Rm| ≤ r⁻²` on `P⁺ = P(x; r, r²)` and
`∫_B |v_{t'}| dg_{t'} ≤ 1` for `t' ∈ [t, t + r²]`, then `|v| ≤ C(n, α) r⁻ⁿ` on `P(x; r/2, r²/4)`.

The statement is `Bamler.StdParabolic.HypA`/`ConclA` of `StdParabolicEstimates`, unchanged. The
route is the one of the project notes
(§4.3), carried out in `…the project notes`.

## Scope

* **Dimension `n ≥ 2`** (hypothesis `2 ≤ Module.finrank ℝ E`): the Sobolev inequality behind the
  mean-value estimate is proved only in dimension `≥ 2`. Dimensions `0` and `1` are excluded, not
  handled.
* **`τ = r²` only**; the `τ < r²` data form of (a) is not addressed.
* No completeness, compactness of `M` or connectedness: the only global hypothesis on the geometry
  is the field `HypBall.isCompact_closure` of `HypA` (relative compactness of `B_{g_t}(x, r)`).
* The constant `conjConstA n α` depends only on `n` and `α`, and `α > 0` is assumed.

## Proof

Fix `(s, y)` with `t < s ≤ t + r²/4` and `d_{g_t}(x, y) < r/2`, and put `ρ = r/10`.
* **Regularization (A5).** For `ε > 0`, `u_ε = √(v² + ε²) - ε` is smooth, `0 ≤ u_ε ≤ |v|`, and
  `-∂_t u_ε ≤ Δ u_ε + 2θ u_ε` wherever `|½ tr ∂_t g| ≤ θ` (`regSqrt_backward_subsolution`).
* **Mean value.** The local backward mean-value inequality
  `RicciFlow.Analysis.Parabolic.CompactBall.geometric_local_backward_mean_value` is applied to
  `u_ε` on `[s, s + 4ρ²] × B_{g_t}(y, 2ρ)` with reference metric `q = g_t`:
  * `θ = κ = n² r⁻²` from `|Ric|, |R| ≤ n² |Rm|`; `Λ = e^{2n²}` from the metric comparison
    `metric_inner_exp_bounds_of_curvature_bound`;
  * `B̄_{g_t}(y, 4ρ) ⊆ B_{g_t}(x, r)` is compact; the metric family is locally smooth on the
    window (A4, `locallySmoothOn_of_Icc_subset_regular`).
* **Mass.** `∫∫ u_ε ≤ ∫∫ |v| ≤ 4ρ²` by `HypA.mass`, so `u_ε(s, y) ≤ 4 C₀ / |B_{g_t}(y, ρ)|`.
* **Noncollapsing (A6).** Bishop–Gromov at `x`, a midpoint `z` and `y` turns
  `|B_{g_t}(x, r)| ≥ α rⁿ` into `|B_{g_t}(y, r/10)| ≥ α rⁿ / volConstA n`
  (`volume_ball_ge_of_hypA`).
* `ε → 0` gives the bound for `s > t`; the bottom slice `s = t` follows by joint continuity (A7).

## Main results

* `conclA_order_zero`: **Lemma 9.15(a) at order `(0, 0)`, `τ = r²`**, for `n ≥ 2`.
* `Lemma915aInteriorDimAt n m₁ m₂`, `Lemma915aInteriorAt m₁ m₂`: the corrected statement
  `Lemma915aAt m₁ m₂` restricted to `τ = r²` (in a fixed dimension `n`, resp. in all
  dimensions); `Lemma915aAt.lemma915aInteriorAt`.
* `lemma915aInteriorDimAt_zero_zero`: `Lemma915aInteriorDimAt n 0 0` for every `n ≥ 2`.
  `Lemma915aInteriorAt 0 0` itself is not proved: dimensions `0` and `1` are open.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `exists_mid_of_riemannianEDistOf_lt_add` from
`exists_riemannianEDistOf_lt_of_lt_add` in
`Geometry/Flow/RicciFlow/Surgery/Topology/SpatialBoundedCurvatureAtDistance.lean`. Changes: renamed;
the proof is otherwise copied (61 of its 62 code lines occur in DG's proof).
-/

open Set Filter Bundle MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Bamler.StdParabolic

section Regularization

/-- The regularized absolute value `regSqrt ε z = √(z² + ε²) - ε`: smooth for `ε > 0`, with
`0 ≤ regSqrt ε z ≤ |z| ≤ regSqrt ε z + ε`. -/
def regSqrt (ε z : ℝ) : ℝ := Real.sqrt (z ^ 2 + ε ^ 2) - ε

/-- `regSqrt ε z ≥ 0`. -/
theorem regSqrt_nonneg (ε z : ℝ) : 0 ≤ regSqrt ε z := by
  unfold regSqrt
  have h : ε ≤ Real.sqrt (z ^ 2 + ε ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg z])
  linarith

/-- `regSqrt ε z ≤ |z|` for `ε ≥ 0`. -/
theorem regSqrt_le_abs {ε : ℝ} (hε : 0 ≤ ε) (z : ℝ) : regSqrt ε z ≤ |z| := by
  unfold regSqrt
  have h1 : z ^ 2 + ε ^ 2 ≤ (|z| + ε) ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  have h : Real.sqrt (z ^ 2 + ε ^ 2) ≤ |z| + ε :=
    calc Real.sqrt (z ^ 2 + ε ^ 2) ≤ Real.sqrt ((|z| + ε) ^ 2) := Real.sqrt_le_sqrt h1
      _ = |z| + ε := Real.sqrt_sq (add_nonneg (abs_nonneg z) hε)
  linarith

/-- `|z| ≤ regSqrt ε z + ε`. -/
theorem abs_le_regSqrt_add (ε z : ℝ) : |z| ≤ regSqrt ε z + ε := by
  unfold regSqrt
  have h : |z| ≤ Real.sqrt (z ^ 2 + ε ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg ε])
  linarith

/-- `√(z² + ε²) > 0` for `ε > 0`. -/
theorem sqrt_sq_add_sq_pos {ε : ℝ} (hε : 0 < ε) (z : ℝ) : 0 < Real.sqrt (z ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

/-- `regSqrt ε` has derivative `z / √(z² + ε²)` at `z`, for `ε > 0`. -/
theorem hasDerivAt_regSqrt {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (regSqrt ε) (z / Real.sqrt (z ^ 2 + ε ^ 2)) z := by
  have hpos : z ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h : HasDerivAt (regSqrt ε) _ z :=
    (((hasDerivAt_pow 2 z).add_const (ε ^ 2)).sqrt hpos).sub_const ε
  refine h.congr_deriv ?_
  have hs := sqrt_sq_add_sq_pos hε z
  field_simp
  norm_num

/-- The derivative of `regSqrt ε` is `z ↦ z / √(z² + ε²)`, for `ε > 0`. -/
theorem deriv_regSqrt {ε : ℝ} (hε : 0 < ε) :
    deriv (regSqrt ε) = fun z => z / Real.sqrt (z ^ 2 + ε ^ 2) := by
  funext z
  exact (hasDerivAt_regSqrt hε z).deriv

/-- The derivative of `z ↦ z / √(z² + ε²)` (the second derivative of `regSqrt ε`). -/
theorem hasDerivAt_deriv_regSqrt {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (fun w => w / Real.sqrt (w ^ 2 + ε ^ 2))
      ((1 * Real.sqrt (z ^ 2 + ε ^ 2) - z * (z / Real.sqrt (z ^ 2 + ε ^ 2))) /
        Real.sqrt (z ^ 2 + ε ^ 2) ^ 2) z := by
  have hpos : z ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hs : HasDerivAt (fun w => Real.sqrt (w ^ 2 + ε ^ 2))
      (z / Real.sqrt (z ^ 2 + ε ^ 2)) z := by
    have h := hasDerivAt_regSqrt hε z
    have h2 := h.add_const ε
    simpa only [regSqrt, sub_add_cancel] using h2
  exact (hasDerivAt_id z).div hs (sqrt_sq_add_sq_pos hε z).ne'

/-- `regSqrt ε` is convex: its second derivative is nonnegative, for `ε > 0`. -/
theorem deriv_deriv_regSqrt_nonneg {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    0 ≤ deriv (deriv (regSqrt ε)) z := by
  rw [deriv_regSqrt hε, (hasDerivAt_deriv_regSqrt hε z).deriv]
  apply div_nonneg _ (sq_nonneg _)
  have hs := sqrt_sq_add_sq_pos hε z
  have hsq : Real.sqrt (z ^ 2 + ε ^ 2) ^ 2 = z ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have h : z * (z / Real.sqrt (z ^ 2 + ε ^ 2)) ≤ Real.sqrt (z ^ 2 + ε ^ 2) := by
    rw [mul_div_assoc', div_le_iff₀ hs]
    nlinarith [sq_nonneg ε]
  linarith

/-- `regSqrt ε` is smooth for `ε > 0`. -/
theorem contDiff_regSqrt {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (regSqrt ε) := by
  unfold regSqrt
  apply ContDiff.sub _ contDiff_const
  apply ContDiff.sqrt (by fun_prop)
  intro z
  positivity

/-- `z · regSqrt'(z) = z² / √(z² + ε²) ≤ 2 regSqrt ε z`. -/
theorem mul_deriv_regSqrt_le {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    z * (z / Real.sqrt (z ^ 2 + ε ^ 2)) ≤ 2 * regSqrt ε z := by
  unfold regSqrt
  have hs := sqrt_sq_add_sq_pos hε z
  have hsq : Real.sqrt (z ^ 2 + ε ^ 2) ^ 2 = z ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  rw [mul_div_assoc', div_le_iff₀ hs]
  nlinarith [sq_nonneg (Real.sqrt (z ^ 2 + ε ^ 2) - ε)]

/-- `z · regSqrt'(z) = z² / √(z² + ε²) ≥ 0`. -/
theorem mul_deriv_regSqrt_nonneg {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    0 ≤ z * (z / Real.sqrt (z ^ 2 + ε ^ 2)) := by
  rw [mul_div_assoc']
  exact div_nonneg (mul_self_nonneg z) (sqrt_sq_add_sq_pos hε z).le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The regularized absolute value of a conjugate heat solution is a backward subsolution**
(adaptation A5). If `v` solves `-∂_t v = Δ_{g_t} v + ½ tr(∂_t g_t) v` on `[c, d]` and
`|½ tr ∂_t g| ≤ θ` at `(t', z)`, `t' ∈ (c, d)`, then `u = regSqrt ε ∘ v` satisfies
`-∂_t u ≤ Δ_{g_{t'}} u + 2θ u` at `(t', z)`. -/
theorem regSqrt_backward_subsolution (g : ℝ → SmoothRiemannianMetric I M) {c d ε θ : ℝ}
    (hε : 0 < ε) {v : ℝ → M → ℝ} (hv : IsConjugateHeatOn g c d v) {t' : ℝ} (ht' : t' ∈ Ioo c d)
    (z : M) (htr : |(1 / 2) * traceTimeDerivMetric I g t' z| ≤ θ) :
    -deriv (fun s => regSqrt ε (v s z)) t' ≤
      laplacian (Geometry.Connection.LeviCivita (g t')) (g t') (fun y => regSqrt ε (v t' y)) z +
        2 * θ * regSqrt ε (v t' z) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hderiv : deriv (fun s => regSqrt ε (v s z)) t' =
      (v t' z / Real.sqrt (v t' z ^ 2 + ε ^ 2)) *
        (-laplacian (Geometry.Connection.LeviCivita (g t')) (g t') (v t') z -
          (1 / 2) * traceTimeDerivMetric I g t' z * v t' z) := by
    have h := (hasDerivAt_regSqrt hε (v t' z)).comp t' (hv.equation t' ht' z)
    rw [show (fun s => regSqrt ε (v s z)) = regSqrt ε ∘ fun r => v r z from rfl, h.deriv]
    rfl
  have hslice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v t') := hv.sliceSmooth t' (Ioo_subset_Icc_self ht')
  have hlap : laplacian (Geometry.Connection.LeviCivita (g t')) (g t')
      (fun y => regSqrt ε (v t' y)) z =
      deriv (regSqrt ε) (v t' z) * laplacian (Geometry.Connection.LeviCivita (g t')) (g t')
        (v t') z + deriv (deriv (regSqrt ε)) (v t' z) *
        (g t').inner z (gradientFun (g t') (v t') z) (gradientFun (g t') (v t') z) := by
    apply laplacian_comp
    · exact (contDiff_regSqrt hε).differentiable (by simp)
    · rw [deriv_regSqrt hε]
      exact (hasDerivAt_deriv_regSqrt hε (v t' z)).differentiableAt
    · intro y
      exact (hslice y).mdifferentiableAt (by simp)
    · exact gradientFun_mdiffAt (g t') hslice z
  have hgrad : 0 ≤ deriv (deriv (regSqrt ε)) (v t' z) *
      (g t').inner z (gradientFun (g t') (v t') z) (gradientFun (g t') (v t') z) :=
    mul_nonneg (deriv_deriv_regSqrt_nonneg hε (v t' z)) (metric_inner_self_nonneg _ _ _)
  have hd1 : deriv (regSqrt ε) (v t' z) = v t' z / Real.sqrt (v t' z ^ 2 + ε ^ 2) := by
    rw [deriv_regSqrt hε]
  rw [hd1] at hlap
  have hreact : (1 / 2) * traceTimeDerivMetric I g t' z *
      (v t' z * (v t' z / Real.sqrt (v t' z ^ 2 + ε ^ 2))) ≤ 2 * θ * regSqrt ε (v t' z) := by
    have h1 := mul_deriv_regSqrt_le hε (v t' z)
    have h2 := mul_deriv_regSqrt_nonneg hε (v t' z)
    have h3 := (le_abs_self ((1 / 2) * traceTimeDerivMetric I g t' z)).trans htr
    have hθ : 0 ≤ θ := (abs_nonneg _).trans htr
    calc (1 / 2) * traceTimeDerivMetric I g t' z *
          (v t' z * (v t' z / Real.sqrt (v t' z ^ 2 + ε ^ 2)))
        ≤ θ * (v t' z * (v t' z / Real.sqrt (v t' z ^ 2 + ε ^ 2))) :=
          mul_le_mul_of_nonneg_right h3 h2
      _ ≤ θ * (2 * regSqrt ε (v t' z)) := mul_le_mul_of_nonneg_left h1 hθ
      _ = 2 * θ * regSqrt ε (v t' z) := by ring
  rw [hderiv, hlap]
  have key : -((v t' z / Real.sqrt (v t' z ^ 2 + ε ^ 2)) *
      (-laplacian (Geometry.Connection.LeviCivita (g t')) (g t') (v t') z -
        (1 / 2) * traceTimeDerivMetric I g t' z * v t' z)) =
      (v t' z / Real.sqrt (v t' z ^ 2 + ε ^ 2)) *
        laplacian (Geometry.Connection.LeviCivita (g t')) (g t') (v t') z +
      (1 / 2) * traceTimeDerivMetric I g t' z *
        (v t' z * (v t' z / Real.sqrt (v t' z ^ 2 + ε ^ 2))) := by ring
  rw [key]
  linarith [hreact, hgrad]

end Regularization

section FlowGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- **Local smoothness of the metric family on a window of regular times** (adaptation A4). If
`[a, b]`, `a < b`, consists of regular times of a DifferentialGeometry Ricci flow, the metric
family has local smooth coefficient extensions on `[a, b]` (`LocallySmoothOn`). -/
theorem locallySmoothOn_of_Icc_subset_regular {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S) {a b : ℝ} (hab : a < b)
    (hreg : Icc a b ⊆ D.regular) : LocallySmoothOn S.base.metric (Icc a b) :=
  locallySmoothOn_of_jointContMDiffOn_closed S.base.metric hab
    (hS.smoothMetric.metricCLMSection_contMDiffOn hreg)

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- The curvature hypothesis `|Rm| ≤ r⁻²` in squared form. -/
theorem rmNormSq_le_of_curvDerivNorm_le (g : SmoothRiemannianMetric I M) (z : M) {K : ℝ}
    (h : curvDerivNorm 0 g z ≤ K) :
    normSq0S g z 4 (metricRm04 g z) ≤ K ^ 2 := by
  have h0 : 0 ≤ curvDerivNormSq 0 g z := normSq0S_nonneg _ _ _ _
  have h2 : curvDerivNormSq 0 g z ≤ K ^ 2 := by
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  exact h2

omit [SigmaCompactSpace M] in
/-- Under `|Rm| ≤ K` at a point, `Ric ≥ -n² K g` there. -/
theorem ricci_ge_of_curvDerivNorm_le {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {s : ℝ} (z : M) {K : ℝ} (hK : 0 ≤ K) (h : curvDerivNorm 0 (S.base.metric s) z ≤ K)
    (w : TangentSpace I z) :
    -((Module.finrank ℝ E : ℝ) ^ 2 * K) * (S.base.metric s).inner z w w ≤
      ricciTensor (S.base.metric s) z w w := by
  have hsq := rmNormSq_le_of_curvDerivNorm_le (S.base.metric s) z h
  have hb := ricci_quadratic_form_bound_of_solution_curvature_bound S (t := s) z w hsq
  rw [Real.sqrt_sq hK] at hb
  have := (abs_le.mp hb).1
  linarith

omit [SigmaCompactSpace M] in
/-- Under Ricci flow and `|Rm| ≤ K` at `(s, z)`, `s` a regular time inside a closed carrier slab,
`|½ tr_{g_s} ∂_s g_s| = |R| ≤ n² K`. -/
theorem abs_half_traceTimeDerivMetric_le {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S) {a b s : ℝ}
    (hcarrier : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular) (hs : s ∈ Ioo a b)
    (z : M) {K : ℝ} (hK : 0 ≤ K) (h : curvDerivNorm 0 (S.base.metric s) z ≤ K) :
    |(1 / 2) * traceTimeDerivMetric I S.base.metric s z| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * K := by
  have hpde := metricPDE_Icc S hS hcarrier hregular s (Ioo_subset_Icc_self hs)
  have hpde' : ∀ (y : M) (v w : TangentSpace I y),
      HasDerivAt (fun u => (S.base.metric u).inner y v w)
        (-2 * ricciTensor (S.base.metric s) y v w) s := fun y v w =>
    (hpde y v w).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  rw [traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow S.base.metric hpde' z]
  have hR := scalar_abs_le_rm (S.base.metric s) z
  have hsq := rmNormSq_le_of_curvDerivNorm_le (S.base.metric s) z h
  have hsqrt : Real.sqrt (normSq0S (S.base.metric s) z 4 (metricRm04At (S.base.metric s) z)) ≤
      K := by
    rw [← Real.sqrt_sq hK]
    exact Real.sqrt_le_sqrt hsq
  have hn : (0 : ℝ) ≤ (Module.finrank ℝ (TangentSpace I z) : ℝ) ^ 2 := by positivity
  have hR' := hR.trans (mul_le_mul_of_nonneg_left hsqrt hn)
  rw [show (1 / 2 : ℝ) * (-2 * metricScalarAt (S.base.metric s) z) =
    -metricScalarAt (S.base.metric s) z by ring, abs_neg]
  exact hR'

omit [I.Boundaryless] [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Midpoints.** If `d_g(x, z) < r₁ + r₂` with `r₁, r₂ > 0`, some `w` has `d_g(x, w) < r₁` and
`d_g(w, z) < r₂`. A copy of DifferentialGeometry's `exists_riemannianEDistOf_lt_of_lt_add`
(module `Geometry/Flow/RicciFlow/Surgery/Topology/SpatialBoundedCurvatureAtDistance`), restated
here to keep the import list of this file free of the surgery development. -/
theorem exists_mid_of_riemannianEDistOf_lt_add (g : SmoothRiemannianMetric I M)
    {x z : M} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : riemannianEDistOf (I := I) g x z < ENNReal.ofReal (r₁ + r₂)) :
    ∃ w, riemannianEDistOf (I := I) g x w < ENNReal.ofReal r₁ ∧
      riemannianEDistOf (I := I) g w z < ENNReal.ofReal r₂ := by
  by_cases hxz : riemannianEDistOf (I := I) g x z < ENNReal.ofReal r₁
  · refine ⟨z, hxz, ?_⟩
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr₂
  rw [not_lt] at hxz
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_edistOf_lt g h
  set L := metricPathELength (I := I) g γ 0 1 with hL
  have hLtop : L ≠ ⊤ := ne_top_of_lt hlen
  have hLr : L.toReal < r₁ + r₂ := by
    have h' := (ENNReal.toReal_lt_toReal hLtop ENNReal.ofReal_ne_top).mpr hlen
    rwa [ENNReal.toReal_ofReal (by linarith)] at h'
  set m : ℝ := max (L.toReal - r₂) 0 with hm
  have hmr : m < r₁ := max_lt (by linarith) hr₁
  set c : ℝ := (m + r₁) / 2 with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ m := le_max_right _ _
    rw [hc]
    linarith
  have hcr₁ : c < r₁ := by
    rw [hc]
    linarith
  have hcL : L.toReal - r₂ < c := by
    have : L.toReal - r₂ ≤ m := le_max_left _ _
    rw [hc]
    linarith
  have hcont : ContinuousOn (fun s => riemannianEDistOf (I := I) g x (γ s)) (Icc 0 1) :=
    (Geometry.Riemannian.continuous_riemannianEDist g x).comp_continuousOn hγ.continuousOn
  have hmem : ENNReal.ofReal c ∈ Icc (riemannianEDistOf (I := I) g x (γ 0))
      (riemannianEDistOf (I := I) g x (γ 1)) := by
    rw [hγ0, hγ1, riemannianEDistOf_self]
    exact ⟨bot_le, (ENNReal.ofReal_le_ofReal hcr₁.le).trans hxz⟩
  obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc zero_le_one hcont hmem
  refine ⟨γ s, ?_, ?_⟩
  · change riemannianEDistOf (I := I) g x (γ s) = _ at hsc
    rw [hsc]
    exact (ENNReal.ofReal_lt_ofReal_iff hr₁).mpr hcr₁
  · have h0 : riemannianEDistOf (I := I) g x (γ s) ≤ metricPathELength (I := I) g γ 0 s := by
      have h' := edistOf_le_metricPathELength g hs.1 (hγ.mono (Icc_subset_Icc le_rfl hs.2))
      rwa [hγ0] at h'
    have h1 : riemannianEDistOf (I := I) g (γ s) z ≤ metricPathELength (I := I) g γ s 1 := by
      have h' := edistOf_le_metricPathELength g hs.2 (hγ.mono (Icc_subset_Icc hs.1 le_rfl))
      rwa [hγ1] at h'
    have hadd : metricPathELength (I := I) g γ 0 s + metricPathELength (I := I) g γ s 1 = L := by
      let _ : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      exact Manifold.pathELength_add hs.1 hs.2
    have hsum : ENNReal.ofReal c + riemannianEDistOf (I := I) g (γ s) z <
        ENNReal.ofReal c + ENNReal.ofReal r₂ := by
      calc
        _ ≤ metricPathELength (I := I) g γ 0 s + metricPathELength (I := I) g γ s 1 := by
          rw [← hsc]
          exact add_le_add h0 h1
        _ = L := hadd
        _ < ENNReal.ofReal (c + r₂) := by
          rw [← ENNReal.ofReal_toReal hLtop]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
        _ = _ := ENNReal.ofReal_add hc0 hr₂.le
    exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hsum

/-- **Metric comparison on `P⁺`.** Under `HypA` at `τ = r²`, for `s ∈ [t, t + r²]` and
`z ∈ B_{g_t}(x, r)`, `g_t ≤ e^{2n²} g_s` and `g_s ≤ e^{2n²} g_t` as quadratic forms at `z`. -/
theorem metric_comparison_of_hypA {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn S) {v : ℝ → M → ℝ} {x : M} {t r α : ℝ}
    (h : HypA S v x t r (r ^ 2) α) {s : ℝ} (hs : s ∈ Icc t (t + r ^ 2)) {z : M}
    (hz : riemannianEDistOf (S.base.metric t) x z < ENNReal.ofReal r) (w : TangentSpace I z) :
    (S.base.metric t).inner z w w ≤
        Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2) * (S.base.metric s).inner z w w ∧
      (S.base.metric s).inner z w w ≤
        Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2) * (S.base.metric t).inner z w w := by
  have hr := h.r_pos
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hwin : uIcc t (t + r ^ 2) = Icc t (t + r ^ 2) := uIcc_of_le (by linarith)
  have hRm : ∀ s' ∈ Icc t (t + r ^ 2),
      normSq0S (S.base.metric s') z 4 (S.base.rm04 s' z) ≤ ((r ^ 2)⁻¹) ^ 2 := by
    intro s' hs'
    exact rmNormSq_le_of_curvDerivNorm_le (S.base.metric s') z
      (h.curvature (s', z) ⟨by rw [hwin]; exact hs', hz⟩)
  have ht : t ∈ Icc t (t + r ^ 2) := ⟨le_rfl, by linarith⟩
  have hcmp := metric_inner_exp_bounds_of_curvature_bound S hS h.carrier h.regular z hRm hs ht w
  rw [Real.sqrt_sq (inv_nonneg.mpr hr2.le)] at hcmp
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have habs : |s - t| ≤ r ^ 2 := by
    rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
  have harg : 2 * n ^ 2 * (r ^ 2)⁻¹ * |s - t| ≤ 2 * n ^ 2 := by
    have h1 : (r ^ 2)⁻¹ * |s - t| ≤ 1 := by
      rw [inv_mul_le_iff₀ hr2]; linarith
    have hn : 0 ≤ 2 * n ^ 2 := by positivity
    nlinarith
  have hexp : Real.exp (2 * n ^ 2 * (r ^ 2)⁻¹ * |s - t|) ≤ Real.exp (2 * n ^ 2) :=
    Real.exp_le_exp.mpr harg
  have hgs := metric_inner_self_nonneg (S.base.metric s) z w
  have hgt := metric_inner_self_nonneg (S.base.metric t) z w
  constructor
  · have h1 := hcmp.1
    have h2 : (S.base.metric t).inner z w w ≤
        Real.exp (2 * n ^ 2 * (r ^ 2)⁻¹ * |s - t|) * (S.base.metric s).inner z w w := by
      have he := Real.exp_pos (2 * n ^ 2 * (r ^ 2)⁻¹ * |s - t|)
      have hmul := mul_le_mul_of_nonneg_left h1 he.le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      exact hmul
    exact h2.trans (mul_le_mul_of_nonneg_right hexp hgs)
  · exact hcmp.2.trans (mul_le_mul_of_nonneg_right hexp hgt)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Triangle inequality in the form used for ball inclusions. -/
theorem riemannianEDistOf_lt_of_lt_of_le (g : SmoothRiemannianMetric I M) {x p w : M}
    {a b c : ℝ} (hxp : riemannianEDistOf g x p < ENNReal.ofReal a)
    (hpw : riemannianEDistOf g p w ≤ ENNReal.ofReal b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (habc : a + b ≤ c) : riemannianEDistOf g x w < ENNReal.ofReal c :=
  calc riemannianEDistOf g x w ≤ riemannianEDistOf g x p + riemannianEDistOf g p w :=
        riemannianEDistOf_triangle g x p w
    _ < ENNReal.ofReal a + ENNReal.ofReal b :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpw) hxp hpw
    _ = ENNReal.ofReal (a + b) := (ENNReal.ofReal_add ha hb).symm
    _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal habc

/-- The Bishop–Gromov constant `2ⁿ e^{n(n-1)}`. -/
def bgConst (d : ℕ) : ℝ := 2 ^ d * Real.exp ((d : ℝ) * ((d - 1 : ℕ) : ℝ))

/-- The Bishop–Gromov constant is positive. -/
theorem bgConst_pos (d : ℕ) : 0 < bgConst d := by
  unfold bgConst; positivity

/-- **One Bishop–Gromov step inside `B_{g_t}(x, r)`.** Under `HypA` at `τ = r²` and `n ≥ 2`, for
`0 < r₁ ≤ R₁ ≤ r` and `B̄_{g_t}(p, R₁) ⊆ B_{g_t}(x, r)`,
`|B_{g_t}(p, R₁)| ≤ 2ⁿ e^{n(n-1)} (R₁/r₁)ⁿ |B_{g_t}(p, r₁)|`. -/
theorem volume_ball_le_of_hypA {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hn : 2 ≤ Module.finrank ℝ E) {v : ℝ → M → ℝ} {x : M} {t r α : ℝ}
    (h : HypA S v x t r (r ^ 2) α) {p : M} {r₁ R₁ : ℝ} (hr₁ : 0 < r₁) (hr₁R₁ : r₁ ≤ R₁)
    (hR₁ : R₁ ≤ r)
    (hsub : riemannianClosedBallOf (S.base.metric t) p R₁ ⊆
      {y | riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal r}) :
    riemannianVolumeMeasure I M (S.base.metric t) (riemannianBallOf (S.base.metric t) p R₁) ≤
      ENNReal.ofReal (bgConst (Module.finrank ℝ E) * (R₁ / r₁) ^ Module.finrank ℝ E) *
        riemannianVolumeMeasure I M (S.base.metric t)
          (riemannianBallOf (S.base.metric t) p r₁) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hr := h.r_pos
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set d := Module.finrank ℝ E with hd
  set n : ℝ := (d : ℝ) with hnr
  have hn1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
    have : 1 ≤ d - 1 := by omega
    exact_mod_cast this
  have hcpt : IsCompact (riemannianClosedBallOf (S.base.metric t) p R₁) :=
    h.isCompact_closure.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
      (hsub.trans subset_closure)
  have hRic : ∀ y ∈ riemannianBallOf (S.base.metric t) p R₁, ∀ w : TangentSpace I y,
      -(((d - 1 : ℕ) : ℝ) * (n / r) ^ 2) * (S.base.metric t).inner y w w ≤
        ricciTensor (S.base.metric t) y w w := by
    intro y hy w
    have hyx : riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal r :=
      hsub (show riemannianEDistOf (S.base.metric t) p y ≤ ENNReal.ofReal R₁ from le_of_lt hy)
    have hcurv := h.curvature (t, y) ⟨left_mem_uIcc, hyx⟩
    have hric := ricci_ge_of_curvDerivNorm_le S y (inv_nonneg.mpr hr2.le) hcurv w
    have hg := metric_inner_self_nonneg (S.base.metric t) y w
    have hq : n ^ 2 * (r ^ 2)⁻¹ ≤ ((d - 1 : ℕ) : ℝ) * (n / r) ^ 2 := by
      rw [div_pow, div_eq_mul_inv]
      have : 0 ≤ n ^ 2 * (r ^ 2)⁻¹ := by positivity
      nlinarith
    nlinarith
  have hbg := volume_mul_pow_le_of_local_ricci_lower_bound (S.base.metric t) p
    (q := n / r) (by positivity) hr₁ hr₁R₁ hcpt hRic
  have hexp : Real.exp (n / r * ((d - 1 : ℕ) : ℝ) * R₁) ≤ Real.exp (n * ((d - 1 : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h1 : n / r * R₁ ≤ n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr]
      exact mul_le_mul_of_nonneg_left hR₁ (by positivity)
    have h2 : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hcoef : 2 ^ d * Real.exp (n / r * ((d - 1 : ℕ) : ℝ) * R₁) * R₁ ^ d ≤
      bgConst d * (R₁ / r₁) ^ d * r₁ ^ d := by
    rw [mul_assoc (bgConst d), ← mul_pow, div_mul_cancel₀ R₁ hr₁.ne']
    unfold bgConst
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity))
      (pow_nonneg (hr₁.le.trans hr₁R₁) d)
  have hstep := hbg.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoef) _)
  rw [ENNReal.ofReal_mul (mul_nonneg (bgConst_pos d).le
    (pow_nonneg (div_nonneg (hr₁.le.trans hr₁R₁) hr₁.le) d)), mul_right_comm] at hstep
  exact (ENNReal.mul_le_mul_iff_left (by simpa using pow_pos hr₁ d) ENNReal.ofReal_ne_top).mp
    hstep

/-- **Bishop–Gromov at the centre with the limit `R → r`.** Under `HypA` at `τ = r²` and `n ≥ 2`,
`|B_{g_t}(x, r)| ≤ 2ⁿ e^{n(n-1)} 8ⁿ |B_{g_t}(x, r/8)|`. -/
theorem volume_center_ball_le_of_hypA {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D} (hn : 2 ≤ Module.finrank ℝ E) {v : ℝ → M → ℝ}
    {x : M} {t r α : ℝ} (h : HypA S v x t r (r ^ 2) α) :
    riemannianVolumeMeasure I M (S.base.metric t)
        {y | riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal r} ≤
      ENNReal.ofReal (bgConst (Module.finrank ℝ E) * 8 ^ Module.finrank ℝ E) *
        riemannianVolumeMeasure I M (S.base.metric t)
          (riemannianBallOf (S.base.metric t) x (r / 8)) := by
  have hr := h.r_pos
  set g := S.base.metric t
  set d := Module.finrank ℝ E
  let R : ℕ → ℝ := fun k => r - r / ((k : ℝ) + 2)
  have hRlt (k : ℕ) : R k < r := by
    have : 0 < r / ((k : ℝ) + 2) := by positivity
    simp only [R]; linarith
  have hRge (k : ℕ) : r / 2 ≤ R k := by
    have h2 : r / ((k : ℝ) + 2) ≤ r / 2 :=
      div_le_div_of_nonneg_left hr.le (by norm_num) (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
    simp only [R]; linarith
  have hmono : Monotone fun k => riemannianBallOf g x (R k) := by
    intro k l hkl y hy
    refine lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal ?_)
    have hkl' : (k : ℝ) + 2 ≤ (l : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hkl 2
    have := div_le_div_of_nonneg_left hr.le (by positivity) hkl'
    simp only [R]; linarith
  have hcover : {y | riemannianEDistOf g x y < ENNReal.ofReal r} ⊆
      ⋃ k, riemannianBallOf g x (R k) := by
    intro y hy
    have hfin : riemannianEDistOf g x y ≠ ⊤ := ne_top_of_lt hy
    have hδ : (riemannianEDistOf g x y).toReal < r := ENNReal.toReal_lt_of_lt_ofReal hy
    obtain ⟨k, hk⟩ := exists_nat_gt (r / (r - (riemannianEDistOf g x y).toReal))
    refine mem_iUnion.mpr ⟨k, ?_⟩
    change riemannianEDistOf g x y < ENNReal.ofReal (R k)
    rw [← ENNReal.ofReal_toReal hfin]
    apply (ENNReal.ofReal_lt_ofReal_iff (by linarith [hRge k])).mpr
    have hpos : 0 < r - (riemannianEDistOf g x y).toReal := by linarith
    have hk2 : r / (r - (riemannianEDistOf g x y).toReal) < (k : ℝ) + 2 := by linarith
    have : r / ((k : ℝ) + 2) < r - (riemannianEDistOf g x y).toReal := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hk2
      linarith
    simp only [R]; linarith
  calc riemannianVolumeMeasure I M g {y | riemannianEDistOf g x y < ENNReal.ofReal r}
      ≤ riemannianVolumeMeasure I M g (⋃ k, riemannianBallOf g x (R k)) := measure_mono hcover
    _ = ⨆ k, riemannianVolumeMeasure I M g (riemannianBallOf g x (R k)) := hmono.measure_iUnion
    _ ≤ _ := by
      apply iSup_le
      intro k
      have hstep := volume_ball_le_of_hypA hn h (p := x) (r₁ := r / 8) (R₁ := R k)
        (by positivity) (by linarith [hRge k]) (hRlt k).le (fun y hy =>
          lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (hRlt k)))
      refine hstep.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      apply mul_le_mul_of_nonneg_left _ (bgConst_pos d).le
      apply pow_le_pow_left₀ (div_nonneg (by linarith [hRge k]) (by positivity))
      rw [div_le_iff₀ (by positivity)]
      linarith [hRlt k]

/-- The volume constant `volConstA n = (2ⁿ e^{n(n-1)})³ · 8ⁿ · 3ⁿ · (15/4)ⁿ` of the
noncollapsing step. -/
def volConstA (d : ℕ) : ℝ :=
  bgConst d * 8 ^ d * (bgConst d * 3 ^ d) * (bgConst d * (15 / 4 : ℝ) ^ d)

/-- The volume constant is positive. -/
theorem volConstA_pos (d : ℕ) : 0 < volConstA d := by
  unfold volConstA; have := bgConst_pos d; positivity

/-- **Small-ball noncollapsing** (adaptation A6). Under `HypA` at `τ = r²` and `n ≥ 2`, every
`y ∈ B_{g_t}(x, r/2)` satisfies `α rⁿ ≤ volConstA n · |B_{g_t}(y, r/10)|`. Proof: Bishop–Gromov
at `x` (with `R → r`), at a midpoint `z` and at `y`. -/
theorem volume_ball_ge_of_hypA {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hn : 2 ≤ Module.finrank ℝ E) {v : ℝ → M → ℝ} {x : M} {t r α : ℝ}
    (h : HypA S v x t r (r ^ 2) α) {y : M}
    (hy : riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal (r / 2)) :
    ENNReal.ofReal (α * r ^ Module.finrank ℝ E) ≤
      ENNReal.ofReal (volConstA (Module.finrank ℝ E)) *
        riemannianVolumeMeasure I M (S.base.metric t)
          (riemannianBallOf (S.base.metric t) y (r / 10)) := by
  have hr := h.r_pos
  set g := S.base.metric t
  set d := Module.finrank ℝ E
  set μ := riemannianVolumeMeasure I M g
  have hK := bgConst_pos d
  obtain ⟨z, hxz, hzy⟩ := exists_mid_of_riemannianEDistOf_lt_add g (r₁ := r / 4) (r₂ := r / 4)
    (by positivity) (by positivity) (by rwa [show r / 4 + r / 4 = r / 2 by ring])
  have hzx : riemannianEDistOf g z x < ENNReal.ofReal (r / 4) := by
    rwa [riemannianEDistOf_comm]
  have hyz : riemannianEDistOf g y z < ENNReal.ofReal (r / 4) := by
    rwa [riemannianEDistOf_comm]
  have hA := volume_center_ball_le_of_hypA hn h
  have hincl1 : riemannianBallOf g x (r / 8) ⊆ riemannianBallOf g z (3 * r / 8) := by
    intro w hw
    exact riemannianEDistOf_lt_of_lt_of_le g hzx hw.le (by positivity) (by positivity)
      (by linarith)
  have hB := volume_ball_le_of_hypA hn h (p := z) (r₁ := r / 8) (R₁ := 3 * r / 8)
    (by positivity) (by linarith) (by linarith) (fun w hw =>
      riemannianEDistOf_lt_of_lt_of_le g hxz hw (by positivity) (by positivity) (by linarith))
  have hincl2 : riemannianBallOf g z (r / 8) ⊆ riemannianBallOf g y (3 * r / 8) := by
    intro w hw
    exact riemannianEDistOf_lt_of_lt_of_le g hyz hw.le (by positivity) (by positivity)
      (by linarith)
  have hC := volume_ball_le_of_hypA hn h (p := y) (r₁ := r / 10) (R₁ := 3 * r / 8)
    (by positivity) (by linarith) (by linarith) (fun w hw =>
      riemannianEDistOf_lt_of_lt_of_le g hy hw (by positivity) (by positivity) (by linarith))
  have h3 : 3 * r / 8 / (r / 8) = 3 := by field_simp
  have h154 : 3 * r / 8 / (r / 10) = 15 / 4 := by field_simp; ring
  rw [h3] at hB
  rw [h154] at hC
  have hvol := h.volume_ge
  calc ENNReal.ofReal (α * r ^ d) ≤ μ {y | riemannianEDistOf g x y < ENNReal.ofReal r} := hvol
    _ ≤ ENNReal.ofReal (bgConst d * 8 ^ d) * μ (riemannianBallOf g x (r / 8)) := hA
    _ ≤ ENNReal.ofReal (bgConst d * 8 ^ d) * μ (riemannianBallOf g z (3 * r / 8)) :=
        mul_le_mul_right (measure_mono hincl1) _
    _ ≤ ENNReal.ofReal (bgConst d * 8 ^ d) *
          (ENNReal.ofReal (bgConst d * 3 ^ d) * μ (riemannianBallOf g z (r / 8))) :=
        mul_le_mul_right hB _
    _ ≤ ENNReal.ofReal (bgConst d * 8 ^ d) *
          (ENNReal.ofReal (bgConst d * 3 ^ d) * μ (riemannianBallOf g y (3 * r / 8))) :=
        mul_le_mul_right (mul_le_mul_right (measure_mono hincl2) _) _
    _ ≤ ENNReal.ofReal (bgConst d * 8 ^ d) * (ENNReal.ofReal (bgConst d * 3 ^ d) *
          (ENNReal.ofReal (bgConst d * (15 / 4 : ℝ) ^ d) * μ (riemannianBallOf g y (r / 10)))) :=
        mul_le_mul_right (mul_le_mul_right hC _) _
    _ = ENNReal.ofReal (volConstA d) * μ (riemannianBallOf g y (r / 10)) := by
        have hsplit : ENNReal.ofReal (volConstA d) = ENNReal.ofReal (bgConst d * 8 ^ d) *
            ENNReal.ofReal (bgConst d * 3 ^ d) * ENNReal.ofReal (bgConst d * (15 / 4 : ℝ) ^ d) := by
          unfold volConstA
          rw [ENNReal.ofReal_mul (p := bgConst d * 8 ^ d * (bgConst d * 3 ^ d)) (by positivity),
            ENNReal.ofReal_mul (p := bgConst d * 8 ^ d) (by positivity)]
        rw [hsplit]
        ring

end FlowGeometry

section Proved

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The mean-value constant of the conjugate estimate in dimension `n`:
`geometricMeanValueConstant n e^{2n²} (n²/100) (n²/100) (2n²/100)`. -/
def meanValueConstA (d : ℕ) : ℝ :=
  RicciFlow.Analysis.Parabolic.geometricMeanValueConstant d
    (Real.exp (2 * (d : ℝ) ^ 2)) ((d : ℝ) ^ 2 / 100) ((d : ℝ) ^ 2 / 100) (2 * (d : ℝ) ^ 2 / 100)

/-- The mean-value constant is positive. -/
theorem meanValueConstA_pos (d : ℕ) : 0 < meanValueConstA d :=
  RicciFlow.Analysis.Parabolic.geometricMeanValueConstant_pos d (Real.exp_pos _) _ _ _

/-- **The constant of Lemma 9.15(a) at order `(0, 0)`, `τ = r²`**:
`conjConstA n α = 4 · meanValueConstA n · volConstA n / α`. It depends only on `n` and `α`. -/
def conjConstA (d : ℕ) (α : ℝ) : ℝ := 4 * meanValueConstA d * volConstA d / α

/-- The constant of Lemma 9.15(a) at order `(0, 0)` is nonnegative for `α > 0`. -/
theorem conjConstA_nonneg (d : ℕ) {α : ℝ} (hα : 0 < α) : 0 ≤ conjConstA d α := by
  unfold conjConstA
  have := meanValueConstA_pos d
  have := volConstA_pos d
  positivity

/-- **Lemma 9.15(a) at order zero, interior times.** Under `HypA` at `τ = r²`, `n ≥ 2` and
`α > 0`: for `t < s ≤ t + r²/4` and `d_{g_t}(x, y) < r/2`, `|v(s, y)| ≤ conjConstA n α / rⁿ`. -/
theorem abs_le_of_hypA_of_lt {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn S) (hn : 2 ≤ Module.finrank ℝ E) {v : ℝ → M → ℝ} {x : M} {t r α : ℝ}
    (hα : 0 < α) (h : HypA S v x t r (r ^ 2) α) {s : ℝ} (hs : s ∈ Ioc t (t + r ^ 2 / 4))
    {y : M} (hy : riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal (r / 2)) :
    |v s y| ≤ conjConstA (Module.finrank ℝ E) α / r ^ Module.finrank ℝ E := by
  have hr := h.r_pos
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set d := Module.finrank ℝ E with hd
  set g := S.base.metric
  set ρ : ℝ := r / 10 with hρdef
  have hρ : 0 < ρ := by positivity
  set θ : ℝ := (d : ℝ) ^ 2 * (r ^ 2)⁻¹ with hθdef
  have hθ : 0 ≤ θ := by positivity
  set B := {z | riemannianEDistOf (g t) x z < ENNReal.ofReal r}
  -- the window `[s, s + 4ρ²]` lies in the open interval `(t, t + r²)`
  have hwin : Icc s (s + 4 * ρ ^ 2) ⊆ Ioo t (t + r ^ 2) := by
    intro s' hs'
    constructor
    · linarith [hs.1, hs'.1]
    · have h1 : s' ≤ t + r ^ 2 / 4 + 4 * ρ ^ 2 := by linarith [hs.2, hs'.2]
      have h2 : 4 * ρ ^ 2 = r ^ 2 / 25 := by rw [hρdef]; ring
      nlinarith
  have hwinI : Icc s (s + 4 * ρ ^ 2) ⊆ Icc t (t + r ^ 2) :=
    hwin.trans Ioo_subset_Icc_self
  have hwinO : Ioo s (s + 4 * ρ ^ 2) ⊆ Ioo t (t + r ^ 2) :=
    Ioo_subset_Icc_self.trans hwin
  -- ball inclusions
  have hball2 : riemannianBallOf (g t) y (2 * ρ) ⊆ B := fun w hw =>
    riemannianEDistOf_lt_of_lt_of_le (g t) hy (le_of_lt hw) (by positivity) (by positivity)
      (by rw [hρdef]; linarith)
  have hclosed4 : riemannianClosedBallOf (g t) y (4 * ρ) ⊆ B := fun w hw =>
    riemannianEDistOf_lt_of_lt_of_le (g t) hy hw (by positivity) (by positivity)
      (by rw [hρdef]; linarith)
  have hK4 : IsCompact (riemannianClosedBallOf (g t) y (4 * ρ)) :=
    h.isCompact_closure.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
      (hclosed4.trans subset_closure)
  have hRic : Geometry.Riemannian.VolumeComparison.ricciBoundedBelowOn (g t)
      (riemannianBallOf (g t) y (4 * ρ)) (-θ) := by
    intro z hz w
    have hzB : z ∈ B := hclosed4
      (show riemannianEDistOf (g t) y z ≤ ENNReal.ofReal (4 * ρ) from le_of_lt hz)
    have hcurv := h.curvature (t, z) ⟨left_mem_uIcc, hzB⟩
    have := ricci_ge_of_curvDerivNorm_le S z (inv_nonneg.mpr hr2.le) hcurv w
    rw [hθdef]
    linarith
  have hg : LocallySmoothOn g (Icc s (s + 4 * ρ ^ 2)) :=
    locallySmoothOn_of_Icc_subset_regular hS (by nlinarith) (hwin.trans h.regular)
  have hpar {s' : ℝ} (hs' : s' ∈ Icc t (t + r ^ 2)) {z : M} (hz : z ∈ B) :
      (s', z) ∈ parabolicNbhd g x t r (r ^ 2) :=
    ⟨by rw [uIcc_of_le (by linarith)]; exact hs', hz⟩
  have htr {s' : ℝ} (hs' : s' ∈ Ioo t (t + r ^ 2)) {z : M} (hz : z ∈ B) :
      |(1 / 2) * traceTimeDerivMetric I g s' z| ≤ θ :=
    abs_half_traceTimeDerivMetric_le hS h.carrier h.regular hs' z (inv_nonneg.mpr hr2.le)
      (h.curvature (s', z) (hpar (Ioo_subset_Icc_self hs') hz))
  -- noncollapsing of `B_{g_t}(y, ρ)`
  have hvolge := volume_ball_ge_of_hypA hn h hy
  have hcl1 : riemannianClosedBallOf (g t) y ρ ⊆ B := fun w hw =>
    riemannianEDistOf_lt_of_lt_of_le (g t) hy hw (by positivity) (by positivity)
      (by rw [hρdef]; linarith)
  have hfin : riemannianVolumeMeasure I M (g t) (riemannianBallOf (g t) y ρ) ≠ ⊤ := by
    let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
    have hc : IsCompact (riemannianClosedBallOf (g t) y ρ) :=
      h.isCompact_closure.of_isClosed_subset
        (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
        (hcl1.trans subset_closure)
    exact ne_top_of_le_ne_top (hc.measure_lt_top).ne (measure_mono fun w
      (hw : riemannianEDistOf (g t) y w < ENNReal.ofReal ρ) => le_of_lt hw)
  set V := (riemannianVolumeMeasure I M (g t)).real (riemannianBallOf (g t) y ρ) with hVdef
  have hKpos := volConstA_pos d
  have hV : α * r ^ d ≤ volConstA d * V := by
    have h1 : ENNReal.ofReal (α * r ^ d) ≤ ENNReal.ofReal (volConstA d * V) := by
      rw [ENNReal.ofReal_mul hKpos.le, hVdef, Measure.real, ENNReal.ofReal_toReal hfin]
      exact hvolge
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hαr : 0 < α * r ^ d := by positivity
  have hVpos : 0 < V := by
    by_contra hcon
    have hcon' : V ≤ 0 := le_of_not_gt hcon
    nlinarith
  have hC₀ := meanValueConstA_pos d
  -- the regularized estimate, for every `ε > 0`
  have hmain : ∀ ε : ℝ, 0 < ε → |v s y| ≤ 4 * meanValueConstA d / V + ε := by
    intro ε hε
    have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry fun s' z => regSqrt ε (v s' z))
        (Icc s (s + 4 * ρ ^ 2) ×ˢ riemannianBallOf (g t) y (2 * ρ)) :=
      (contDiff_regSqrt hε).contMDiff.comp_contMDiffOn
        (h.conjugate.jointSmooth.mono (prod_mono hwin (subset_univ _)))
    have hmv := RicciFlow.Analysis.Parabolic.CompactBall.geometric_local_backward_mean_value
      (g t) hn g y (r := ρ) (a := s) (Λ := Real.exp (2 * (d : ℝ) ^ 2)) (κ := θ) (θ := θ)
      (Q := 2 * θ) (H₀ := ρ ^ 2) hρ le_rfl (Real.one_le_exp (by positivity)) hθ hθ
      (by positivity) hK4 hRic hg (fun s' z => regSqrt ε (v s' z)) hu
      (fun _ _ _ _ => regSqrt_nonneg _ _)
      (fun s' hs' z hz w => (metric_comparison_of_hypA hS h (hwinI hs') (hball2 hz) w).1)
      (fun s' hs' z hz w => (metric_comparison_of_hypA hS h (hwinI hs') (hball2 hz) w).2)
      (fun s' hs' z hz => regSqrt_backward_subsolution g hε h.conjugate (hwinO hs') z
        (htr (hwinO hs') (hball2 hz)))
      (fun s' hs' z hz => (abs_le.mp (htr (hwinO hs') (hball2 hz))).1)
    have hθH : θ * ρ ^ 2 = (d : ℝ) ^ 2 / 100 := by
      rw [hθdef, hρdef]; field_simp; ring
    have hQH : 2 * θ * ρ ^ 2 = 2 * (d : ℝ) ^ 2 / 100 := by
      rw [hθdef, hρdef]; field_simp; ring
    rw [hθH, hQH] at hmv
    change ENNReal.ofReal (regSqrt ε (v s y)) ≤
      ENNReal.ofReal (meanValueConstA d / (ρ ^ 2 * V)) * _ at hmv
    have hmass : (∫⁻ t' in Icc s (s + 4 * ρ ^ 2), ∫⁻ z in riemannianBallOf (g t) y (2 * ρ),
        ENNReal.ofReal (regSqrt ε (v t' z)) ∂riemannianVolumeMeasure I M (g t')) ≤
        ENNReal.ofReal (4 * ρ ^ 2) := by
      calc (∫⁻ t' in Icc s (s + 4 * ρ ^ 2), ∫⁻ z in riemannianBallOf (g t) y (2 * ρ),
            ENNReal.ofReal (regSqrt ε (v t' z)) ∂riemannianVolumeMeasure I M (g t'))
          ≤ ∫⁻ _ in Icc s (s + 4 * ρ ^ 2), (1 : ℝ≥0∞) := by
            apply setLIntegral_mono' measurableSet_Icc
            intro t' ht'
            calc (∫⁻ z in riemannianBallOf (g t) y (2 * ρ),
                  ENNReal.ofReal (regSqrt ε (v t' z)) ∂riemannianVolumeMeasure I M (g t'))
                ≤ ∫⁻ z in riemannianBallOf (g t) y (2 * ρ),
                  ENNReal.ofReal |v t' z| ∂riemannianVolumeMeasure I M (g t') :=
                  lintegral_mono fun z => ENNReal.ofReal_le_ofReal (regSqrt_le_abs hε.le _)
              _ ≤ ∫⁻ z in B, ENNReal.ofReal |v t' z| ∂riemannianVolumeMeasure I M (g t') :=
                  lintegral_mono_set hball2
              _ ≤ 1 := h.mass t' (hwinI ht')
        _ = ENNReal.ofReal (4 * ρ ^ 2) := by
            rw [setLIntegral_const, one_mul, Real.volume_Icc]
            ring_nf
    have hcoef : 0 ≤ meanValueConstA d / (ρ ^ 2 * V) := by positivity
    have h1 := hmv.trans (mul_le_mul_right hmass _)
    rw [← ENNReal.ofReal_mul hcoef] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have h3 : meanValueConstA d / (ρ ^ 2 * V) * (4 * ρ ^ 2) = 4 * meanValueConstA d / V := by
      field_simp
    rw [h3] at h2
    linarith [abs_le_regSqrt_add ε (v s y)]
  have hfinal : |v s y| ≤ 4 * meanValueConstA d / V :=
    le_of_forall_pos_le_add hmain
  refine hfinal.trans ?_
  have hlow : α * r ^ d / volConstA d ≤ V := by
    rw [div_le_iff₀ hKpos]; linarith
  calc 4 * meanValueConstA d / V ≤ 4 * meanValueConstA d / (α * r ^ d / volConstA d) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
    _ = conjConstA d α / r ^ d := by
        unfold conjConstA
        field_simp

/-- **Journal Lemma 9.15(a) at order `(0, 0)` in the interior case `τ = r²`**, for `n ≥ 2`. Under
`HypA` (with `τ = r²`) and `α > 0`, `|v| ≤ conjConstA n α · r⁻ⁿ` on `P(x; r/2, r²/4)`, bottom slice
included; the data conjunct of `ConclA` follows since its extra terms are nonnegative. The
constant depends only on `n` and `α`. No completeness, compactness of `M` or connectedness is
assumed. -/
theorem conclA_order_zero {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn S) (hn : 2 ≤ Module.finrank ℝ E) {v : ℝ → M → ℝ} {x : M} {t r α : ℝ}
    (hα : 0 < α) (h : HypA S v x t r (r ^ 2) α) :
    ConclA S v x t r (r ^ 2) (conjConstA (Module.finrank ℝ E) α) 0 0 := by
  have hr := h.r_pos
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set d := Module.finrank ℝ E with hd
  set C := conjConstA d α
  have hC := conjConstA_nonneg d hα
  have hmin : min (r ^ 2) (r ^ 2 / 4) = r ^ 2 / 4 := min_eq_right (by linarith)
  have hbound : ∀ p ∈ parabolicNbhd S.base.metric x t (r / 2) (min (r ^ 2) (r ^ 2 / 4)),
      mixedDerivNorm S.base.metric 0 0 v p.1 p.2 ≤
        C * r ^ (-((Module.finrank ℝ E + 0 + 2 * 0 : ℕ) : ℤ)) := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    rw [hmin, uIcc_of_le (by linarith)] at hs
    have hsI : s ∈ Icc t (t + r ^ 2) := ⟨hs.1, by linarith [hs.2]⟩
    have hzpow : C * r ^ (-((Module.finrank ℝ E + 0 + 2 * 0 : ℕ) : ℤ)) = C / r ^ d := by
      simp only [add_zero, mul_zero, zpow_neg, zpow_natCast, div_eq_mul_inv, hd]
    rw [hzpow]
    change funDerivNorm (S.base.metric s) 0 (fun z => iteratedDeriv 0 (fun s' => v s' z) s) y ≤ _
    simp only [iteratedDeriv_zero]
    rw [funDerivNorm_zero _ (h.conjugate.sliceSmooth s hsI)]
    rcases eq_or_lt_of_le hs.1 with hst | hst
    · -- the bottom slice, by joint continuity (adaptation A7)
      subst hst
      have hcont : ContinuousOn (fun s' => v s' y) (Icc t (t + r ^ 2)) :=
        h.conjugate.jointCont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s' hs' => ⟨hs', mem_univ _⟩)
      have hcw : ContinuousWithinAt (fun s' => |v s' y|) (Ioc t (t + r ^ 2 / 4)) t :=
        (continuous_abs.continuousAt.comp_continuousWithinAt
          (hcont.continuousWithinAt ⟨le_rfl, by linarith⟩)).mono
          (fun s' hs' => ⟨hs'.1.le, by linarith [hs'.2]⟩)
      have hmem : t ∈ closure (Ioc t (t + r ^ 2 / 4)) := by
        rw [closure_Ioc (by linarith)]
        exact ⟨le_rfl, by linarith⟩
      exact hcw.closure_le hmem continuousWithinAt_const
        (fun s' hs' => abs_le_of_hypA_of_lt hS hn hα h hs' hy)
    · exact abs_le_of_hypA_of_lt hS hn hα h ⟨hst, hs.2⟩ hy
  refine ⟨fun _ => hbound, fun K hK p hp => ?_⟩
  have hsum : 0 ≤ ∑ m ∈ Finset.range (0 + 2 * 0 + 1), K m := by
    apply Finset.sum_nonneg
    intro m hm
    have hx : riemannianEDistOf (S.base.metric t) x x < ENNReal.ofReal r := by
      rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr hr
    exact (mul_nonneg (zpow_nonneg hr.le _) (funDerivNorm_nonneg _ _ _ _)).trans
      (hK m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) x hx)
  have := mul_nonneg hC hsum
  linarith [hbound p hp]

end Proved

universe u

/-- **Journal Lemma 9.15(a), interior case `τ = r²`, in dimension `n`, at order `(m₁, m₂)`.** For
every `α > 0` there is a constant `C` such that every instance of `HypA` with `τ = r²` on a
manifold modelled on `ℝⁿ` (`𝓡 n`, in a fixed universe) satisfies `ConclA` at order `(m₁, m₂)`.
This is `Lemma915aAt m₁ m₂` restricted to `τ = r²` and to the dimension `n`. -/
def Lemma915aInteriorDimAt (n m₁ m₂ : ℕ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (D : RealTimeInterval) (S : SolutionOn (I := 𝓡 n) (M := M) D),
    IsSolutionOn S → ∀ (v : ℝ → M → ℝ) (x : M) (t r : ℝ),
      HypA S v x t r (r ^ 2) α → ConclA S v x t r (r ^ 2) C m₁ m₂

/-- **Journal Lemma 9.15(a), interior case `τ = r²`, at order `(m₁, m₂)`**: the corrected statement
`Lemma915aAt m₁ m₂` restricted to `τ = r²`, in every dimension. Defined analogously to
`Lemma915bInteriorAt`; for (a) at `τ = r²` no extra regularity of the times is needed. At order
`(0, 0)` only the dimensions `n ≥ 2` are proved (`lemma915aInteriorDimAt_zero_zero`). -/
def Lemma915aInteriorAt (m₁ m₂ : ℕ) : Prop := ∀ n : ℕ, Lemma915aInteriorDimAt.{u} n m₁ m₂

/-- The full Lemma 9.15(a) at an order implies its interior case. -/
theorem Lemma915aAt.lemma915aInteriorAt {m₁ m₂ : ℕ} (h : Lemma915aAt.{u} m₁ m₂) :
    Lemma915aInteriorAt.{u} m₁ m₂ := by
  intro n α hα
  obtain ⟨C, hC⟩ := h n α hα
  exact ⟨C, fun M _ _ _ _ _ D S hS v x t r hA => hC M D S hS v x t r (r ^ 2) hA⟩

/-- **Lemma 9.15(a) holds at order `(0, 0)` in the interior case `τ = r²` in every dimension
`n ≥ 2`**, with the constant `conjConstA n α`. Dimensions `0` and `1` are not covered. -/
theorem lemma915aInteriorDimAt_zero_zero (n : ℕ) (hn : 2 ≤ n) :
    Lemma915aInteriorDimAt.{u} n 0 0 := by
  intro α hα
  refine ⟨conjConstA n α, ?_⟩
  intro M _ _ _ _ _ D S hS v x t r h
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have h1 := conclA_order_zero hS (by rw [hfin]; exact hn) hα h
  rwa [hfin] at h1

end Bamler.StdParabolic
