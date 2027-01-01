/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.CompactBallSignedGradientBound
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesConjugate
import RicciFlow.Geometry.Metric.Family.AffineTimeChange
import DifferentialGeometry.Geometry.Curvature.ScalarGradientNorm
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Covariant

/-!
# Lemma 9.15(a) at order `(1, 0)`, interior case `τ = r²`, with a bottom buffer

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.15(a)
(`Lem_std_par_est`), for the conjugate heat equation `□* v = (-∂_t - Δ + R) v = 0`, at order
`(m₁, m₂) = (1, 0)` in the interior case `τ = r²`, **away from the bottom slice**.

## Statement proved (`conclA_order_one_buffer`)

Under `HypA S v x t r (r²) α` (unchanged), `n = dim M ≥ 2`, `α > 0` and `δ > 0`:
`|∇v|_{g_s}(y) ≤ gradConstA n α δ · r^{-n-1}` for every `(s, y)` in the **buffer region**
`[t + δr², t + r²/8] × B_{g_t}(x, r/4)`.

* This is **not** `ConclA … 1 0`: the times start at `t + δr²` instead of `t`, the times stop at
  `t + r²/8` instead of `t + r²/4`, and the ball has radius `r/4` instead of `r/2`. The region is
  empty for `δ > 1/8`.
* The constant `gradConstA n α δ` (`= √(gradConstSqA n α δ)`) depends only on `n`, `α` and `δ`;
  `δ` enters only through the first-derivative Shi constant `shiConstA n δ`, `α` only through the
  order-`(0, 0)` constant `conjConstA n α`.
* The bottom slice `s = t` is out of reach of this route: `HypA` gives no bound on `|∇Rm|` at the
  initial time (finding F2 of `project notes
  the project notes`). By finding F3 there, the buffer form suffices for the consumer Theorem 9.12(f).

No completeness, compactness of `M` or connectedness is assumed: the only global hypothesis on
the geometry is the field `HypBall.isCompact_closure` of `HypA`.

## Proof (the five steps of `…the project notes` §5)

Fix `(s, y)` in the region and put `ρ = r/16`; all windows below lie in `(t, t + r²/4]`.
1. **Reflection.** With `g'(σ) = g(-σ)` and `W(σ) = v(-σ)`, the conjugate heat equation becomes
   `∂_σ W = Δ W - R W` (potential `V = R`, from `½ tr ∂_t g = -R`), and `g'` has metric derivative
   `-2S` with `S = -Ric` (`metricRicciAt_apply_eq_ricciTensor`); so `S - Ric = -2 Ric ≤ 2n² r⁻²`.
2. **`|∇R|` from `curvDerivNorm 1`.** `|∇R|² ≤ n⁶ |∇Rm|²`
   (`scalar_gradNormSq_le_curvDerivNorm_one`), from DifferentialGeometry's
   `scalar_gradient_normSq_le_nablaRm` and the identity `curvDerivNormSq_one_eq_normSq_iterCov`,
   proved here by unfolding at `k = 1`. The module `DerivativeNormCompatibility` is not needed.
3. **Shi with forward terminal-ball capture.** `|∇Rm|(s', z) ≤ shiConstA n δ · r⁻³` for
   `s' ∈ [t + δr², t + r²]` (`curvDerivNorm_one_le_of_hypA`), from DifferentialGeometry's
   `shi_curvDerivNorm_on_terminal_ball` on the window `[s' - δr², s']`; the terminal ball
   `B̄_{g_{s'}}(z, e^{-n²} r/8)` lies in `B_{g_t}(z, r/4)` by the forward capture lemma
   `forward_dist_lt_of_ball_subset` (metric comparison under `HypA`).
4. **`|W| ≤ A`** on the window with `A = conjConstA n α · r⁻ⁿ`, from the order-`(0, 0)` bound
   `abs_le_of_hypA_of_lt` on `B_{g_t}(x, r/2) × (t, t + r²/4]`; this is what forces the ball
   `B_{g_t}(x, r/4)` and the top time `t + r²/8`.
5. **Energy to mean value.** The compact-ball pointwise bound
   `RicciFlow.Analysis.Parabolic.CompactBall.signed_potential_gradient_bound` (energy of a ramped
   shift of `W`, mean value of `ρ⁴ G A² + |∇W|²`, conversion of the integrals) at `(-s, y)` with
   reference metric `g_t` and scale `ρ`, followed by Bishop–Gromov doubling
   `|B̄_{g_t}(y, r/4)| ≤ 2ⁿ e^{n(n-1)} 6ⁿ |B_{g_t}(y, r/16)|` (`volume_ball_le_of_hypA`) and the
   arithmetic `gradBound_arith`.

## Main results

* `conclA_order_one_buffer`: the estimate above.
* `Lemma915aBufferDimAt n δ`: the uniform form in dimension `n` (manifolds modelled on `ℝⁿ`,
  constant depending on `n`, `α`, `δ`); `lemma915aBufferDimAt` proves it for `n ≥ 2`, `δ > 0`.
-/

open Set Filter Bundle MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis.Parabolic.Energy
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Bamler.StdParabolic

section CurvatureDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- `|∇Rm|²` (DifferentialGeometry's `curvDerivNormSq 1`) is the squared norm of the first
iterated covariant derivative `iterCov g 4 Rm 1` of the `(0, 4)` curvature tensor. -/
theorem curvDerivNormSq_one_eq_normSq_iterCov (g : SmoothRiemannianMetric I M) (x : M) :
    curvDerivNormSq 1 g x = normSq0S g x 5 (iterCov g 4 (metricRm04 g) 1 x) := by
  unfold curvDerivNormSq
  change normSq0S g x 5 (curvCovDerivStep g 0 (metricRm04 g) x) = _
  rw [curvStep_eq_covStep]
  rfl

omit [SigmaCompactSpace M] in
/-- **`|∇R|² ≤ n⁶ |∇Rm|²`** with `|∇Rm| = curvDerivNorm 1`. -/
theorem scalar_gradNormSq_le_curvDerivNorm_one (g : SmoothRiemannianMetric I M) (x : M) :
    g.inner x (gradientFun g (metricScalarAt g) x) (gradientFun g (metricScalarAt g) x) ≤
      (Module.finrank ℝ E : ℝ) ^ 6 * curvDerivNorm 1 g x ^ 2 := by
  have h := scalar_gradient_normSq_le_nablaRm g x
  rw [← curvDerivNormSq_one_eq_normSq_iterCov] at h
  have h0 : 0 ≤ curvDerivNormSq 1 g x := normSq0S_nonneg _ _ _ _
  rwa [curvDerivNorm, Real.sq_sqrt h0]

omit [SigmaCompactSpace M] in
/-- Under `|Rm| ≤ K` at a point, `|R| ≤ n² K` there. -/
theorem abs_scalar_le_of_curvDerivNorm_le (g : SmoothRiemannianMetric I M) (z : M) {K : ℝ}
    (hK : 0 ≤ K) (h : curvDerivNorm 0 g z ≤ K) :
    |metricScalarAt g z| ≤ (Module.finrank ℝ E : ℝ) ^ 2 * K := by
  have hR := scalar_abs_le_rm g z
  have hsq := rmNormSq_le_of_curvDerivNorm_le g z h
  have hsqrt : Real.sqrt (normSq0S g z 4 (metricRm04At g z)) ≤ K := by
    rw [← Real.sqrt_sq hK]
    exact Real.sqrt_le_sqrt hsq
  have hn : (0 : ℝ) ≤ (Module.finrank ℝ (TangentSpace I z) : ℝ) ^ 2 := by positivity
  exact hR.trans (mul_le_mul_of_nonneg_left hsqrt hn)

end CurvatureDerivative

section Forward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- **Forward ball capture under `HypA`.** Under `HypA` at `τ = r²`, if the closed ball
`B̄_{g_t}(y, R₀)` lies in `B_{g_t}(x, r)`, `s ∈ [t, t + r²]` and `d_{g_s}(y, z) < e^{-n²} R₀`,
then `d_{g_t}(y, z) < R₀`. -/
theorem forward_dist_lt_of_ball_subset {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S) {v : ℝ → M → ℝ} {x : M}
    {t r α : ℝ} (h : HypA S v x t r (r ^ 2) α) {y z : M} {s R₀ : ℝ} (hR₀ : 0 < R₀)
    (hs : s ∈ Icc t (t + r ^ 2))
    (hsub : ∀ w, riemannianEDistOf (S.base.metric t) y w ≤ ENNReal.ofReal R₀ →
      riemannianEDistOf (S.base.metric t) x w < ENNReal.ofReal r)
    (hz : riemannianEDistOf (S.base.metric s) y z <
      ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) ^ 2) * R₀)) :
    riemannianEDistOf (S.base.metric t) y z < ENNReal.ofReal R₀ := by
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  set c : ℝ := Real.exp (-n ^ 2) with hcdef
  have hc : 0 < c := Real.exp_pos _
  have hc2 : c ^ 2 * Real.exp (2 * n ^ 2) = 1 := by
    rw [hcdef, sq, ← Real.exp_add, ← Real.exp_add,
      show -n ^ 2 + -n ^ 2 + 2 * n ^ 2 = 0 by ring, Real.exp_zero]
  have hbound : ∀ w : M, riemannianEDistOf (S.base.metric t) y w ≤ ENNReal.ofReal R₀ →
      ∀ u : TangentSpace I w,
        c ^ 2 * (S.base.metric t).inner w u u ≤ (S.base.metric s).inner w u u := by
    intro w hw u
    have h1 := (metric_comparison_of_hypA hS h hs (hsub w hw) u).1
    calc c ^ 2 * (S.base.metric t).inner w u u
        ≤ c ^ 2 * (Real.exp (2 * n ^ 2) * (S.base.metric s).inner w u u) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (S.base.metric s).inner w u u := by rw [← mul_assoc, hc2, one_mul]
  have hyz := DifferentialGeometry.Geometry.Riemannian.riemannianEDistOf_le_of_metric_lower_on_ball
    (S.base.metric t) (S.base.metric s) y z hc hbound hz
  have hfin : riemannianEDistOf (S.base.metric s) y z ≠ ⊤ :=
    ne_top_of_lt (hz.trans_le le_top)
  have hreal : (riemannianEDistOf (S.base.metric s) y z).toReal < c * R₀ :=
    (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 hz |>.trans_le
      (by rw [ENNReal.toReal_ofReal (by positivity)])
  apply hyz.trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff hR₀).2
  rw [div_lt_iff₀ hc]
  linarith

/-- The first-derivative Shi constant of the buffer estimate:
`shiConstA n δ = 2 · shiLocalUniformBound n 1 (δ/4) (e^{-n²} / (128 e^{n²δ} e^{n²δ/4})) / √δ`,
from DifferentialGeometry's `shi_curvDerivNorm_on_terminal_ball` on windows of length `δr²` with
terminal balls of radius `e^{-n²} r/8`. -/
def shiConstA (d : ℕ) (δ : ℝ) : ℝ :=
  2 * shiLocalUniformBound d 1 (δ / 4)
      (Real.exp (-(d : ℝ) ^ 2) /
        (128 * Real.exp ((d : ℝ) ^ 2 * δ) * Real.exp ((d : ℝ) ^ 2 * δ / 4))) / Real.sqrt δ

/-- The first-derivative Shi constant is nonnegative. -/
theorem shiConstA_nonneg (d : ℕ) (δ : ℝ) : 0 ≤ shiConstA d δ :=
  div_nonneg (mul_nonneg zero_le_two (shiLocalUniformBound_nonneg _ _ _ _)) (Real.sqrt_nonneg _)

/-- **Shi's first-derivative bound above the buffer, under `HypA`.** Under `HypA` at `τ = r²`,
for `δ > 0`, `s ∈ [t + δr², t + r²]` and a point `z` whose closed ball `B̄_{g_t}(z, r/4)` lies in
`B_{g_t}(x, r)`, `|∇Rm|_{g_s}(z) ≤ shiConstA n δ · r⁻³`. -/
theorem curvDerivNorm_one_le_of_hypA {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S) {v : ℝ → M → ℝ} {x : M}
    {t r α : ℝ} (h : HypA S v x t r (r ^ 2) α) {δ : ℝ} (hδ : 0 < δ) {s : ℝ}
    (hs : s ∈ Icc (t + δ * r ^ 2) (t + r ^ 2)) {z : M}
    (hz : ∀ w, riemannianEDistOf (S.base.metric t) z w ≤ ENNReal.ofReal (r / 4) →
      riemannianEDistOf (S.base.metric t) x w < ENNReal.ofReal r) :
    curvDerivNorm 1 (S.base.metric s) z ≤ shiConstA (Module.finrank ℝ E) δ / r ^ 3 := by
  have hr := h.r_pos
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hδr : 0 < δ * r ^ 2 := by positivity
  have hst : s ∈ Icc t (t + r ^ 2) := ⟨by linarith [hs.1], hs.2⟩
  have hwin : Icc (s - δ * r ^ 2) s ⊆ Icc t (t + r ^ 2) := fun s' hs' =>
    ⟨by linarith [hs.1, hs'.1], hs'.2.trans hs.2⟩
  have hwinO : Ioo (s - δ * r ^ 2) s ⊆ Ioo t (t + r ^ 2) := fun s' hs' =>
    ⟨by linarith [hs.1, hs'.1], hs'.2.trans_le hs.2⟩
  have hE := Real.exp_pos (-(Module.finrank ℝ E : ℝ) ^ 2)
  set R : ℝ := Real.exp (-(Module.finrank ℝ E : ℝ) ^ 2) * r / 8 with hRdef
  have hR : 0 < R := by positivity
  have hcap : ∀ w ∈ riemannianClosedBallOf (S.base.metric s) z R,
      riemannianEDistOf (S.base.metric t) x w < ENNReal.ofReal r := by
    intro w hw
    refine hz w (le_of_lt (forward_dist_lt_of_ball_subset hS h (by positivity) hst hz ?_))
    refine (show riemannianEDistOf (S.base.metric s) z w ≤ ENNReal.ofReal R from hw).trans_lt ?_
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    rw [hRdef]
    nlinarith
  have hcpt : IsCompact (riemannianClosedBallOf (S.base.metric s) z R) :=
    h.isCompact_closure.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
      (fun w hw => subset_closure (hcap w hw))
  have hcurv' : ∀ s' ∈ Icc (s - δ * r ^ 2) s,
      ∀ w ∈ riemannianClosedBallOf (S.base.metric s) z R,
        curvDerivNormSq 0 (S.base.metric s') w ≤ ((r ^ 2)⁻¹) ^ 2 := by
    intro s' hs' w hw
    have h1 := h.curvature (s', w) ⟨by rw [uIcc_of_le (by linarith)]; exact hwin hs', hcap w hw⟩
    exact rmNormSq_le_of_curvDerivNorm_le _ _ h1
  have hsh := shi_curvDerivNorm_on_terminal_ball S hS (a := s - δ * r ^ 2) (b := s)
    (K := (r ^ 2)⁻¹) (R := R) (by linarith) (by positivity) hR (hwin.trans h.carrier)
    (hwinO.trans h.regular) z hcpt hcurv' 1 s ⟨by linarith, le_rfl⟩ z (by
      change riemannianEDistOf (S.base.metric s) z z ≤ _
      rw [riemannianEDistOf_self]; exact bot_le)
  refine hsh.trans (le_of_eq ?_)
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have e0 : s - (s - δ * r ^ 2) = δ * r ^ 2 := by ring
  have e1 : (r ^ 2)⁻¹ * (δ * r ^ 2 / 4) = δ / 4 := by field_simp
  have e2 : (Module.finrank ℝ E : ℝ) ^ 2 * (r ^ 2)⁻¹ * (δ * r ^ 2) =
      (Module.finrank ℝ E : ℝ) ^ 2 * δ := by field_simp
  have e3 : (Module.finrank ℝ E : ℝ) ^ 2 * (r ^ 2)⁻¹ * (δ * r ^ 2 / 4) =
      (Module.finrank ℝ E : ℝ) ^ 2 * δ / 4 := by field_simp
  have e4 : Real.sqrt (r ^ 2)⁻¹ = r⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
  have e5 : Real.sqrt (δ * r ^ 2 / 4) = Real.sqrt δ * (r / 2) := by
    rw [show δ * r ^ 2 / 4 = δ * (r / 2) ^ 2 by ring, Real.sqrt_mul hδ.le,
      Real.sqrt_sq (by positivity)]
  have hE1 := Real.exp_pos ((Module.finrank ℝ E : ℝ) ^ 2 * δ)
  have hE2 := Real.exp_pos ((Module.finrank ℝ E : ℝ) ^ 2 * δ / 4)
  have e6 : R / (4 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * δ)) * r⁻¹ /
      (4 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * δ / 4)) =
      Real.exp (-(Module.finrank ℝ E : ℝ) ^ 2) /
        (128 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * δ) *
          Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * δ / 4)) := by
    rw [hRdef]
    field_simp
    ring
  rw [e0, e1, e2, e3, e4, e5, pow_one, e6]
  unfold shiConstA
  field_simp

end Forward

section Arithmetic

/-- **The arithmetic of the buffer estimate.** With `ρ = r/16` and `A = C₀ r⁻ⁿ`: if
`V₂ ≤ V₄ ≤ W₀ V_ρ` (volumes of `B̄(y, 2ρ)`, `B̄(y, 4ρ)`, `B(y, ρ)`), the bound produced by the
compact-ball gradient estimate is at most `X · r^{-2(n+1)}`, with `X` free of `r` and of the
volumes. -/
theorem gradBound_arith (d : ℕ) {r Cmv Λ sΛ cT E Sh C₀ W₀ nR Vρ V₂ V₄ : ℝ} (hr : 0 < r)
    (hCmv : 0 ≤ Cmv) (hΛ : 0 ≤ Λ) (hsΛ : 0 ≤ sΛ) (hcT : 0 ≤ cT) (hE : 0 ≤ E) (hW₀ : 0 ≤ W₀)
    (hVρ : 0 ≤ Vρ) (hV₂ : 0 ≤ V₂) (hV₂₄ : V₂ ≤ V₄) (hV₄ : V₄ ≤ W₀ * Vρ) :
    Cmv / ((r / 16) ^ 2 * Vρ) *
        (E * (Λ * (r / 16)⁻¹ ^ 2 + cT / (4 * (r / 16) ^ 2)) *
            (8 * (r / 16) ^ 2 * sΛ * (2 * (4 * (C₀ / r ^ d))) ^ 2 * V₄) +
          (r / 16) ^ 4 * (nR ^ 6 * (Sh / r ^ 3) ^ 2) * (C₀ / r ^ d) ^ 2 *
            (4 * (r / 16) ^ 2 * sΛ * V₂)) ≤
      256 * Cmv * sΛ * W₀ * C₀ ^ 2 *
          (512 * E * (Λ + cT / 4) + 4 * nR ^ 6 * Sh ^ 2 / 16 ^ 6) * ((r ^ (d + 1))⁻¹) ^ 2 := by
  have hrd : 0 < r ^ d := pow_pos hr d
  set P : ℝ := 512 * E * (Λ + cT / 4) + 4 * nR ^ 6 * Sh ^ 2 / 16 ^ 6 with hPdef
  have hP1 : 0 ≤ 512 * E * (Λ + cT / 4) := by positivity
  have hP2 : 0 ≤ 4 * nR ^ 6 * Sh ^ 2 / 16 ^ 6 := by
    have : 0 ≤ nR ^ 6 := by
      rw [show nR ^ 6 = (nR ^ 3) ^ 2 by ring]; exact sq_nonneg _
    positivity
  have hT1 : E * (Λ * (r / 16)⁻¹ ^ 2 + cT / (4 * (r / 16) ^ 2)) *
      (8 * (r / 16) ^ 2 * sΛ * (2 * (4 * (C₀ / r ^ d))) ^ 2 * V₄) =
      512 * E * (Λ + cT / 4) * (sΛ * (C₀ / r ^ d) ^ 2 * V₄) := by
    field_simp
    ring
  have hT2 : (r / 16) ^ 4 * (nR ^ 6 * (Sh / r ^ 3) ^ 2) * (C₀ / r ^ d) ^ 2 *
      (4 * (r / 16) ^ 2 * sΛ * V₂) =
      4 * nR ^ 6 * Sh ^ 2 / 16 ^ 6 * (sΛ * (C₀ / r ^ d) ^ 2 * V₂) := by
    field_simp
  have hY : 0 ≤ sΛ * (C₀ / r ^ d) ^ 2 := by positivity
  have hsum : E * (Λ * (r / 16)⁻¹ ^ 2 + cT / (4 * (r / 16) ^ 2)) *
        (8 * (r / 16) ^ 2 * sΛ * (2 * (4 * (C₀ / r ^ d))) ^ 2 * V₄) +
      (r / 16) ^ 4 * (nR ^ 6 * (Sh / r ^ 3) ^ 2) * (C₀ / r ^ d) ^ 2 *
        (4 * (r / 16) ^ 2 * sΛ * V₂) ≤
      (P * (sΛ * (C₀ / r ^ d) ^ 2) * W₀) * Vρ := by
    rw [hT1, hT2]
    have h2 : sΛ * (C₀ / r ^ d) ^ 2 * V₂ ≤ sΛ * (C₀ / r ^ d) ^ 2 * V₄ :=
      mul_le_mul_of_nonneg_left hV₂₄ hY
    have h4 : sΛ * (C₀ / r ^ d) ^ 2 * V₄ ≤ sΛ * (C₀ / r ^ d) ^ 2 * (W₀ * Vρ) :=
      mul_le_mul_of_nonneg_left hV₄ hY
    have h5 : 0 ≤ sΛ * (C₀ / r ^ d) ^ 2 * V₂ := mul_nonneg hY hV₂
    calc 512 * E * (Λ + cT / 4) * (sΛ * (C₀ / r ^ d) ^ 2 * V₄) +
          4 * nR ^ 6 * Sh ^ 2 / 16 ^ 6 * (sΛ * (C₀ / r ^ d) ^ 2 * V₂)
        ≤ 512 * E * (Λ + cT / 4) * (sΛ * (C₀ / r ^ d) ^ 2 * (W₀ * Vρ)) +
          4 * nR ^ 6 * Sh ^ 2 / 16 ^ 6 * (sΛ * (C₀ / r ^ d) ^ 2 * (W₀ * Vρ)) :=
          add_le_add (mul_le_mul_of_nonneg_left h4 hP1)
            (mul_le_mul_of_nonneg_left (h2.trans h4) hP2)
      _ = (P * (sΛ * (C₀ / r ^ d) ^ 2) * W₀) * Vρ := by rw [hPdef]; ring
  have hX : 0 ≤ P * (sΛ * (C₀ / r ^ d) ^ 2) * W₀ := by
    have : 0 ≤ P := add_nonneg hP1 hP2
    positivity
  have hcoef : 0 ≤ Cmv / ((r / 16) ^ 2 * Vρ) := by positivity
  refine (mul_le_mul_of_nonneg_left hsum hcoef).trans ?_
  rcases eq_or_lt_of_le hVρ with h0 | hpos
  · rw [← h0, mul_zero, div_zero, zero_mul]
    have : 0 ≤ P := add_nonneg hP1 hP2
    positivity
  · apply le_of_eq
    field_simp
    ring

end Arithmetic

section Proved

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The mean-value constant of the buffer estimate in dimension `n`:
`geometricMeanValueConstant n e^{2n²} (n²/256) (n²/256) (6n²/256 + 1)`. -/
def gradMeanValueConstA (d : ℕ) : ℝ :=
  RicciFlow.Analysis.Parabolic.geometricMeanValueConstant d (Real.exp (2 * (d : ℝ) ^ 2))
    ((d : ℝ) ^ 2 / 256) ((d : ℝ) ^ 2 / 256) (6 * (d : ℝ) ^ 2 / 256 + 1)

/-- The mean-value constant of the buffer estimate is positive. -/
theorem gradMeanValueConstA_pos (d : ℕ) : 0 < gradMeanValueConstA d :=
  RicciFlow.Analysis.Parabolic.geometricMeanValueConstant_pos d (Real.exp_pos _) _ _ _

/-- The square of the constant of the buffer estimate:
`256 · gradMeanValueConstA n · (e^{2n²})^{n/2} · 2ⁿ e^{n(n-1)} 6ⁿ · (conjConstA n α)² ·
(512 e^{n²/8} (e^{2n²} + c_T/4) + 4 n⁶ (shiConstA n δ)² / 16⁶)`, with `c_T` the time-cutoff
constant `timeCutoffDerivConstant`. -/
def gradConstSqA (d : ℕ) (α δ : ℝ) : ℝ :=
  256 * gradMeanValueConstA d * Real.sqrt (Real.exp (2 * (d : ℝ) ^ 2) ^ d) *
      (bgConst d * 6 ^ d) * conjConstA d α ^ 2 *
    (512 * Real.exp ((d : ℝ) ^ 2 / 8) *
        (Real.exp (2 * (d : ℝ) ^ 2) + timeCutoffDerivConstant / 4) +
      4 * (d : ℝ) ^ 6 * shiConstA d δ ^ 2 / 16 ^ 6)

/-- **The constant of Lemma 9.15(a) at order `(1, 0)` with a bottom buffer `δ`**:
`gradConstA n α δ = √(gradConstSqA n α δ)`. It depends only on `n`, `α` and `δ`. -/
def gradConstA (d : ℕ) (α δ : ℝ) : ℝ := Real.sqrt (gradConstSqA d α δ)

/-- **Journal Lemma 9.15(a) at order `(1, 0)`, interior case `τ = r²`, with a bottom buffer.**
Under `HypA` (with `τ = r²`), `n ≥ 2`, `α > 0` and `δ > 0`: for every `s ∈ [t + δr², t + r²/8]`
and every `y` with `d_{g_t}(x, y) < r/4`,
`|∇v|_{g_s}(y) ≤ gradConstA n α δ · r^{-n-1}`.

The region `[t + δr², t + r²/8] × B_{g_t}(x, r/4)` is strictly above the bottom slice and smaller
than the region `P(x; r/2, r²/4)` of `ConclA`; this is **not** `ConclA … 1 0`. The region is
empty for `δ > 1/8`. No completeness, compactness of `M` or connectedness is assumed. -/
theorem conclA_order_one_buffer {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn S) (hn : 2 ≤ Module.finrank ℝ E) {v : ℝ → M → ℝ} {x : M} {t r α : ℝ}
    (hα : 0 < α) (h : HypA S v x t r (r ^ 2) α) {δ : ℝ} (hδ : 0 < δ) {s : ℝ}
    (hs : s ∈ Icc (t + δ * r ^ 2) (t + r ^ 2 / 8)) {y : M}
    (hy : riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal (r / 4)) :
    mixedDerivNorm S.base.metric 1 0 v s y ≤
      gradConstA (Module.finrank ℝ E) α δ * r ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℤ)) := by
  have hr := h.r_pos
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set d := Module.finrank ℝ E with hd
  set nR : ℝ := (d : ℝ) with hnR
  set g := S.base.metric with hgdef
  set ρ : ℝ := r / 16 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ2 : ρ ^ 2 = r ^ 2 / 256 := by rw [hρdef]; ring
  have hδr : 0 < δ * r ^ 2 := by positivity
  -- the constants
  have hC₀ : 0 < conjConstA d α := by
    unfold conjConstA
    have := meanValueConstA_pos d
    have := volConstA_pos d
    positivity
  set A : ℝ := conjConstA d α / r ^ d with hAdef
  have hA : 0 < A := by positivity
  set Λ : ℝ := Real.exp (2 * nR ^ 2) with hΛdef
  have hΛ : 1 ≤ Λ := Real.one_le_exp (by positivity)
  set θ : ℝ := nR ^ 2 * (r ^ 2)⁻¹ with hθdef
  have hθ : 0 ≤ θ := by positivity
  set K : ℝ := 2 * nR ^ 2 * (r ^ 2)⁻¹ with hKdef
  have hK : 0 ≤ K := by positivity
  set Sh : ℝ := shiConstA d δ with hShdef
  have hSh : 0 ≤ Sh := shiConstA_nonneg d δ
  set G : ℝ := nR ^ 6 * (Sh / r ^ 3) ^ 2 with hGdef
  have hG : 0 ≤ G := by
    have : 0 ≤ nR ^ 6 := by positivity
    positivity
  -- time windows
  have hsI : ∀ σ ∈ Icc (-s - 8 * ρ ^ 2) (-s), -σ ∈ Icc s (s + 8 * ρ ^ 2) := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hsO : ∀ σ ∈ Ioo (-s - 8 * ρ ^ 2) (-s), -σ ∈ Ioo s (s + 8 * ρ ^ 2) := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hsO4 : ∀ σ ∈ Ioo (-s - 4 * ρ ^ 2) (-s), -σ ∈ Ioo s (s + 4 * ρ ^ 2) := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have h48 : Ioo (-s - 4 * ρ ^ 2) (-s) ⊆ Ioo (-s - 8 * ρ ^ 2) (-s) :=
    Ioo_subset_Ioo_left (by nlinarith)
  have hwinA : Icc s (s + 8 * ρ ^ 2) ⊆ Ioc t (t + r ^ 2 / 4) := fun s' hs' =>
    ⟨by linarith [hs.1, hs'.1], by nlinarith [hs.2, hs'.2]⟩
  have hwinI : Icc s (s + 8 * ρ ^ 2) ⊆ Icc t (t + r ^ 2) := fun s' hs' =>
    ⟨(hwinA hs').1.le, by linarith [(hwinA hs').2]⟩
  have hwinO : Icc s (s + 8 * ρ ^ 2) ⊆ Ioo t (t + r ^ 2) := fun s' hs' =>
    ⟨(hwinA hs').1, by linarith [(hwinA hs').2]⟩
  have hσI : ∀ σ ∈ Icc (-s - 8 * ρ ^ 2) (-s), -σ ∈ Icc t (t + r ^ 2) := fun σ hσ =>
    hwinI (hsI σ hσ)
  have hσO : ∀ σ ∈ Ioo (-s - 8 * ρ ^ 2) (-s), -σ ∈ Ioo t (t + r ^ 2) := fun σ hσ =>
    hwinO (Ioo_subset_Icc_self (hsO σ hσ))
  -- balls
  have hball4 : ∀ z ∈ riemannianClosedBallOf (g t) y (4 * ρ),
      riemannianEDistOf (g t) x z < ENNReal.ofReal (r / 2) := fun z hz =>
    riemannianEDistOf_lt_of_lt_of_le (g t) hy hz (by positivity) (by positivity)
      (by rw [hρdef]; linarith)
  have hball4r : ∀ z ∈ riemannianClosedBallOf (g t) y (4 * ρ),
      riemannianEDistOf (g t) x z < ENNReal.ofReal r := fun z hz =>
    (hball4 z hz).trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have h24 : riemannianBallOf (g t) y (2 * ρ) ⊆ riemannianClosedBallOf (g t) y (4 * ρ) :=
    fun _ hz => hz.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hb4 : riemannianBallOf (g t) y (4 * ρ) ⊆ riemannianClosedBallOf (g t) y (4 * ρ) :=
    fun z hz => by
      change riemannianEDistOf (g t) y z ≤ _
      exact le_of_lt hz
  have hcpt : IsCompact (riemannianClosedBallOf (g t) y (4 * ρ)) :=
    h.isCompact_closure.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
      (fun z hz => subset_closure (hball4r z hz))
  have hpar : ∀ s' ∈ Icc t (t + r ^ 2), ∀ z, riemannianEDistOf (g t) x z < ENNReal.ofReal r →
      (s', z) ∈ parabolicNbhd g x t r (r ^ 2) := fun s' hs' z hz =>
    ⟨by rw [uIcc_of_le (by linarith)]; exact hs', hz⟩
  -- (A) the Ricci lower bound of the reference metric `g_t`
  have hRic : ricciBoundedBelowOn (g t) (riemannianBallOf (g t) y (4 * ρ)) (-θ) := by
    intro z hz w
    have hcurv := h.curvature (t, z) (hpar t ⟨le_rfl, by linarith⟩ z (hball4r z (hb4 hz)))
    have := ricci_ge_of_curvDerivNorm_le S z (inv_nonneg.mpr hr2.le) hcurv w
    rw [hθdef]
    linarith
  -- (B) step 1: the reflected family and solution
  have hgref : LocallySmoothOn (fun σ => g (-σ)) (Icc (-s - 8 * ρ ^ 2) (-s)) := by
    have h0 := locallySmoothOn_of_Icc_subset_regular hS (a := s) (b := s + 8 * ρ ^ 2)
      (by nlinarith) (fun s' hs' => h.regular (hwinO hs'))
    have h1 := (h0.comp_affine (-1) 0).mono (show Icc (-s - 8 * ρ ^ 2) (-s) ⊆
      {σ | (-1 : ℝ) * σ + 0 ∈ Icc s (s + 8 * ρ ^ 2)} from fun σ hσ => by
        simpa only [neg_one_mul, add_zero, mem_ofPred_eq] using hsI σ hσ)
    simpa only [neg_one_mul, add_zero] using h1
  have hW : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun σ z => v (-σ) z) (Icc (-s - 8 * ρ ^ 2) (-s) ×ˢ univ) := by
    have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (-p.1, p.2)) := contMDiff_fst.neg.prodMk contMDiff_snd
    have h1 := h.conjugate.jointSmooth.comp hΦ.contMDiffOn
      (fun (p : ℝ × M) (hp : p ∈ Icc (-s - 8 * ρ ^ 2) (-s) ×ˢ univ) =>
        (⟨hwinO (hsI p.1 hp.1), mem_univ _⟩ : (-p.1, p.2) ∈ Ioo t (t + r ^ 2) ×ˢ univ))
    exact h1
  have hV : ∀ σ ∈ Ioo (-s - 4 * ρ ^ 2) (-s),
      MDifferentiable I 𝓘(ℝ, ℝ) (fun z => metricScalarAt (g (-σ)) z) := fun σ _ =>
    (metricScalar_smooth (g (-σ))).mdifferentiable (by simp)
  have hpdeAt : ∀ σ ∈ Ioo (-s - 8 * ρ ^ 2) (-s), ∀ (z : M) (V W : TangentSpace I z),
      HasDerivAt (fun u => (g u).inner z V W) (-2 * ricciTensor (g (-σ)) z V W) (-σ) := by
    intro σ hσ z V W
    have hσ' := hσO σ hσ
    exact (metricPDE_Icc S hS h.carrier h.regular (-σ) (Ioo_subset_Icc_self hσ') z V W).hasDerivAt
      (Icc_mem_nhds hσ'.1 hσ'.2)
  have hmetric : ∀ σ ∈ Ioo (-s - 4 * ρ ^ 2) (-s), ∀ z ∈ riemannianBallOf (g t) y (2 * ρ),
      ∀ V W : TangentSpace I z, HasDerivAt (fun σ' => (g (-σ')).inner z V W)
        (-2 * (-(metricRicciAt (g (-σ)) z)) (vec2 V W)) σ := by
    intro σ hσ z _ V W
    have hc := (hpdeAt σ (h48 hσ) z V W).comp σ (hasDerivAt_neg σ)
    refine hc.congr_deriv ?_
    change -2 * ricciTensor (g (-σ)) z V W * -1 =
      -2 * -(metricRicciAt (g (-σ)) z (vec2 V W))
    rw [metricRicciAt_apply_eq_ricciTensor]
    ring
  have heq : ∀ σ ∈ Ioo (-s - 8 * ρ ^ 2) (-s), ∀ z, HasDerivAt (fun σ' => v (-σ') z)
      (laplacian (metricCov (g (-σ))) (g (-σ)) (v (-σ)) z -
        metricScalarAt (g (-σ)) z * v (-σ) z) σ := by
    intro σ hσ z
    have htr := traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g (hpdeAt σ hσ) z
    have hc := (h.conjugate.equation (-σ) (hσO σ hσ) z).comp σ (hasDerivAt_neg σ)
    refine hc.congr_deriv ?_
    rw [htr]
    change (-laplacian (metricCov (g (-σ))) (g (-σ)) (v (-σ)) z -
      1 / 2 * (-2 * metricScalarAt (g (-σ)) z) * v (-σ) z) * -1 = _
    ring
  -- (C) step 4: the amplitude bound from order `(0, 0)`
  have hbound : ∀ σ ∈ Icc (-s - 8 * ρ ^ 2) (-s),
      ∀ z ∈ riemannianClosedBallOf (g t) y (4 * ρ), |v (-σ) z| ≤ A := fun σ hσ z hz =>
    abs_le_of_hypA_of_lt hS hn hα h (hwinA (hsI σ hσ)) (hball4 z hz)
  -- (D) step 1: `S - Ric = -2 Ric ≤ 2n² r⁻²`
  have hcurvX : ∀ σ ∈ Ioo (-s - 4 * ρ ^ 2) (-s), ∀ z ∈ riemannianBallOf (g t) y (2 * ρ),
      ∀ X : TangentSpace I z,
        (-(metricRicciAt (g (-σ)) z)) (vec2 X X) - metricRicciAt (g (-σ)) z (vec2 X X) ≤
          K * (g (-σ)).inner z X X := by
    intro σ hσ z hz X
    have hcv := h.curvature (-σ, z)
      (hpar _ (Ioo_subset_Icc_self (hσO σ (h48 hσ))) z (hball4r z (h24 hz)))
    have hric := ricci_ge_of_curvDerivNorm_le S z (inv_nonneg.mpr hr2.le) hcv X
    change -(metricRicciAt (g (-σ)) z (vec2 X X)) - metricRicciAt (g (-σ)) z (vec2 X X) ≤
      K * (g (-σ)).inner z X X
    rw [metricRicciAt_apply_eq_ricciTensor, hKdef]
    linarith
  -- (E) the potential `R` is bounded
  have hvabs : ∀ σ ∈ Ioo (-s - 8 * ρ ^ 2) (-s), ∀ z ∈ riemannianClosedBallOf (g t) y (4 * ρ),
      |metricScalarAt (g (-σ)) z| ≤ θ := fun σ hσ z hz =>
    abs_scalar_le_of_curvDerivNorm_le (g (-σ)) z (inv_nonneg.mpr hr2.le)
      (h.curvature (-σ, z) (hpar _ (Ioo_subset_Icc_self (hσO σ hσ)) z (hball4r z hz)))
  -- (F) steps 2 and 3: `|∇R|² ≤ n⁶ (shiConstA n δ)² r⁻⁶`
  have hvgrad : ∀ σ ∈ Ioo (-s - 4 * ρ ^ 2) (-s), ∀ z ∈ riemannianBallOf (g t) y (2 * ρ),
      (g (-σ)).inner z (gradientFun (g (-σ)) (fun w => metricScalarAt (g (-σ)) w) z)
        (gradientFun (g (-σ)) (fun w => metricScalarAt (g (-σ)) w) z) ≤ G := by
    intro σ hσ z hz
    have hσ4 := hsO4 σ hσ
    have hσS : -σ ∈ Icc (t + δ * r ^ 2) (t + r ^ 2) :=
      ⟨by linarith [hs.1, hσ4.1], by nlinarith [hs.2, hσ4.2]⟩
    have hzx : ∀ w, riemannianEDistOf (g t) z w ≤ ENNReal.ofReal (r / 4) →
        riemannianEDistOf (g t) x w < ENNReal.ofReal r := by
      intro w hw
      have hxz : riemannianEDistOf (g t) x z < ENNReal.ofReal (r / 4 + 2 * ρ) :=
        riemannianEDistOf_lt_of_lt_of_le (g t) hy (le_of_lt hz) (by positivity) (by positivity)
          le_rfl
      exact riemannianEDistOf_lt_of_lt_of_le (g t) hxz hw (by positivity) (by positivity)
        (by rw [hρdef]; linarith)
    have hsh := curvDerivNorm_one_le_of_hypA hS h hδ hσS hzx
    have hgr := scalar_gradNormSq_le_curvDerivNorm_one (g (-σ)) z
    have h0 : 0 ≤ curvDerivNorm 1 (g (-σ)) z := Real.sqrt_nonneg _
    have hsq : curvDerivNorm 1 (g (-σ)) z ^ 2 ≤ (Sh / r ^ 3) ^ 2 := pow_le_pow_left₀ h0 hsh 2
    have h6 : 0 ≤ nR ^ 6 := by positivity
    calc _ ≤ nR ^ 6 * curvDerivNorm 1 (g (-σ)) z ^ 2 := hgr
      _ ≤ nR ^ 6 * (Sh / r ^ 3) ^ 2 := mul_le_mul_of_nonneg_left hsq h6
  -- (G) the metric comparison and the volume rate of the reflected family
  have hlower : ∀ σ ∈ Icc (-s - 8 * ρ ^ 2) (-s), ∀ z ∈ riemannianClosedBallOf (g t) y (4 * ρ),
      ∀ w : TangentSpace I z, (g t).inner z w w ≤ Λ * (g (-σ)).inner z w w :=
    fun σ hσ z hz w => (metric_comparison_of_hypA hS h (hσI σ hσ) (hball4r z hz) w).1
  have hupper : ∀ σ ∈ Icc (-s - 8 * ρ ^ 2) (-s), ∀ z ∈ riemannianClosedBallOf (g t) y (4 * ρ),
      ∀ w : TangentSpace I z, (g (-σ)).inner z w w ≤ Λ * (g t).inner z w w :=
    fun σ hσ z hz w => (metric_comparison_of_hypA hS h (hσI σ hσ) (hball4r z hz) w).2
  have hvol : ∀ σ ∈ Ioo (-s - 8 * ρ ^ 2) (-s), ∀ z ∈ riemannianClosedBallOf (g t) y (4 * ρ),
      |(1 / 2) * traceTimeDerivMetric I (fun σ' => g (-σ')) σ z| ≤ θ := by
    intro σ hσ z hz
    have he := RicciFlow.Geometry.Metric.Family.traceTimeDerivMetric_reflect g 0 σ z
    simp only [zero_sub] at he
    rw [he, mul_neg, abs_neg]
    exact abs_half_traceTimeDerivMetric_le hS h.carrier h.regular (hσO σ hσ) z
      (inv_nonneg.mpr hr2.le)
      (h.curvature (-σ, z) (hpar _ (Ioo_subset_Icc_self (hσO σ hσ)) z (hball4r z hz)))
  -- (H) step 5: the compact-ball gradient bound at `(-s, y)`
  have key := RicciFlow.Analysis.Parabolic.CompactBall.signed_potential_gradient_bound (g t) hn
    (fun σ => g (-σ)) y (r := ρ) (b := -s) (Λ := Λ) (κ := θ) (θ := θ) (K := K) (Q := θ)
    (G := G) (A := A) hρ hΛ hθ hθ hK hθ hG hA hcpt hRic hgref (fun σ z => v (-σ) z)
    (fun σ z => metricScalarAt (g (-σ)) z) (fun σ z => -(metricRicciAt (g (-σ)) z)) hW hV
    hmetric heq hbound (fun σ hσ z hz => hcurvX σ hσ z hz _) hvabs hvgrad hlower hupper hvol
  simp only [neg_neg] at key
  have e1 : θ * ρ ^ 2 = nR ^ 2 / 256 := by rw [hθdef, hρ2]; field_simp
  have e2 : (2 * K + 2 * θ + (ρ ^ 2)⁻¹) * ρ ^ 2 = 6 * nR ^ 2 / 256 + 1 := by
    rw [hKdef, hθdef, hρ2]; field_simp; ring
  have e3 : 2 * (θ + θ) * (8 * ρ ^ 2) = nR ^ 2 / 8 := by rw [hθdef, hρ2]; field_simp; ring
  rw [e1, e2, e3] at key
  -- (I) Bishop–Gromov doubling at `y`
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  have hfinρ : riemannianVolumeMeasure I M (g t) (riemannianBallOf (g t) y ρ) ≠ ⊤ :=
    ne_top_of_le_ne_top (hcpt.measure_lt_top).ne (measure_mono fun w
      (hw : riemannianEDistOf (g t) y w < ENNReal.ofReal ρ) =>
        (show riemannianEDistOf (g t) y w ≤ ENNReal.ofReal (4 * ρ) from
          hw.le.trans (ENNReal.ofReal_le_ofReal (by linarith))))
  have hfin4 : riemannianVolumeMeasure I M (g t) (riemannianClosedBallOf (g t) y (4 * ρ)) ≠ ⊤ :=
    (hcpt.measure_lt_top).ne
  have hBG := volume_ball_le_of_hypA hn h (p := y) (r₁ := ρ) (R₁ := 3 * r / 8) hρ
    (by rw [hρdef]; linarith) (by linarith) (fun w hw =>
      riemannianEDistOf_lt_of_lt_of_le (g t) hy hw (by positivity) (by positivity)
        (by linarith))
  have h6 : 3 * r / 8 / ρ = 6 := by rw [hρdef]; field_simp; ring
  rw [h6] at hBG
  have hincl : riemannianClosedBallOf (g t) y (4 * ρ) ⊆ riemannianBallOf (g t) y (3 * r / 8) :=
    fun w hw => lt_of_le_of_lt hw ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (by rw [hρdef]; linarith))
  have hW₀ : 0 ≤ bgConst d * 6 ^ d := by have := bgConst_pos d; positivity
  have hV₄ : (riemannianVolumeMeasure I M (g t)).real (riemannianClosedBallOf (g t) y (4 * ρ)) ≤
      bgConst d * 6 ^ d *
        (riemannianVolumeMeasure I M (g t)).real (riemannianBallOf (g t) y ρ) := by
    have h1 := (measure_mono hincl).trans hBG
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinρ) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hW₀] at h2
  have hV₂₄ : (riemannianVolumeMeasure I M (g t)).real (riemannianClosedBallOf (g t) y (2 * ρ)) ≤
      (riemannianVolumeMeasure I M (g t)).real (riemannianClosedBallOf (g t) y (4 * ρ)) :=
    measureReal_mono (fun w hw => (show riemannianEDistOf (g t) y w ≤ ENNReal.ofReal (2 * ρ)
      from hw).trans (ENNReal.ofReal_le_ofReal (by linarith))) hfin4
  -- (J) the arithmetic
  have hX := key.trans (gradBound_arith d (Cmv := gradMeanValueConstA d) (Λ := Λ)
    (sΛ := Real.sqrt (Λ ^ d)) (cT := timeCutoffDerivConstant) (E := Real.exp (nR ^ 2 / 8))
    (Sh := Sh) (C₀ := conjConstA d α) (W₀ := bgConst d * 6 ^ d) (nR := nR) hr
    (gradMeanValueConstA_pos d).le (zero_le_one.trans hΛ) (Real.sqrt_nonneg _)
    timeCutoffDerivConstant_nonneg (Real.exp_pos _).le hW₀ measureReal_nonneg measureReal_nonneg
    hV₂₄ hV₄)
  -- (K) conclusion
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v s) :=
    h.conjugate.sliceSmooth s (hwinI ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩)
  simp only [mixedDerivNorm, iteratedDeriv_zero]
  rw [funDerivNorm_one _ hsm]
  have hpow : r ^ (-((d + 1 : ℕ) : ℤ)) = (r ^ (d + 1))⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [hpow, gradConstA]
  have hle : gradNormSq (g s) (v s) y ≤ gradConstSqA d α δ * ((r ^ (d + 1))⁻¹) ^ 2 := hX
  calc Real.sqrt (gradNormSq (g s) (v s) y)
      ≤ Real.sqrt (gradConstSqA d α δ * ((r ^ (d + 1))⁻¹) ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt (gradConstSqA d α δ) * (r ^ (d + 1))⁻¹ := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]

end Proved

universe u

/-- **Journal Lemma 9.15(a), order `(1, 0)`, interior case `τ = r²`, with a bottom buffer `δ`, in
dimension `n`.** For every `α > 0` there is a constant `C` such that for every instance of
`HypA` with `τ = r²` on a manifold modelled on `ℝⁿ` (`𝓡 n`, in a fixed universe),
`|∇v|_{g_s}(y) ≤ C r^{-n-1}` on `[t + δr², t + r²/8] × B_{g_t}(x, r/4)`. -/
def Lemma915aBufferDimAt (n : ℕ) (δ : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (D : RealTimeInterval) (S : SolutionOn (I := 𝓡 n) (M := M) D),
    IsSolutionOn S → ∀ (v : ℝ → M → ℝ) (x : M) (t r : ℝ),
      HypA S v x t r (r ^ 2) α → ∀ s ∈ Icc (t + δ * r ^ 2) (t + r ^ 2 / 8), ∀ y : M,
        riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal (r / 4) →
          mixedDerivNorm S.base.metric 1 0 v s y ≤ C * r ^ (-((n + 1 : ℕ) : ℤ))

/-- **The buffer form of Lemma 9.15(a) at order `(1, 0)` holds in every dimension `n ≥ 2` and for
every buffer `δ > 0`**, with the constant `gradConstA n α δ`. -/
theorem lemma915aBufferDimAt (n : ℕ) (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    Lemma915aBufferDimAt.{u} n δ := by
  intro α hα
  refine ⟨gradConstA n α δ, ?_⟩
  intro M _ _ _ _ _ D S hS v x t r h s hs y hy
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have h1 := conclA_order_one_buffer hS (by rw [hfin]; exact hn) hα h hδ hs hy
  rwa [hfin] at h1

end Bamler.StdParabolic
