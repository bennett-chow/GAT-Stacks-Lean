/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimates
import RicciFlow.Geometry.Flow.RicciFlow.HeatGradientCompactBall
import RicciFlow.Geometry.RicciFlowSolution

/-!
# Lemma 9.15(b) at order one without completeness

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.15(b)
(`Lem_std_par_est`), at order `(m₁, m₂) = (1, 0)` in the interior case `τ = r²`.

`Bamler.StdParabolic.conclB_order_one_of_complete` proved this case under the extra hypothesis
that the time slices on `[t - r², t]` are complete. Bamler applies the lemma inside regular
charts, whose slices are not complete; his hypothesis is only that `B_{g_t}(x, r)` is relatively
compact, which is the field `HypBall.isCompact_closure` of `HypB`. This file removes the
completeness hypothesis (gap G3 of
the project notes), the
restriction `n ≥ 1` (gap G8), and connects the result to smooth Ricci flows given by
`RicciFlow.Geometry.IsRicciFlowOn` (gap G6).

## Proof

Fix `(q, y)` in the conclusion region `P(x; r/2, -r²/4)` and put `ρ = e^{-n²} r / 16`. The
compact-ball gradient estimate `RicciFlow.Geometry.HeatGradient.heat_gradNormSq_le_of_compactBall`
is applied at `(q, y)` at scale `ρ`, on the window `[q - θρ², q]`:
- the closed ball `B̄_{g_{q-θρ²}}(y, ρ)` lies in `B_{g_t}(y, r/8)` by the ball capture lemma
  `flow_dist_lt_of_ball_subset` (the metrics are uniformly equivalent under `|Rm| ≤ r⁻²`), hence
  in `B_{g_t}(x, 5r/8)`; being closed, it is compact;
- `|Rm| ≤ r⁻² ≤ ρ⁻²` and `|u| ≤ A` there by `HypB`;
- `|∇Rm| ≤ H(n) ρ⁻³` there by DifferentialGeometry's compact-ball local Shi estimate
  `shi_curvDerivNorm_on_terminal_ball`, applied at each point `z` of the ball with the terminal
  ball `B̄_{g_t}(z, r/4) ⊆ B_{g_t}(x, 7r/8)` and the window `[t - r², t]`
  (`curvDerivNorm_one_le_of_closedBall_subset`).

In dimension `0` every gradient vanishes.

## Main results

* `flow_dist_lt_of_ball_subset`: ball capture at any radius.
* `curvDerivNorm_one_le_of_closedBall_subset`: `|∇Rm| ≤ shiGradConst n r⁻³` on
  `[t - r²/2, t]` at every point whose terminal ball `B̄_{g_t}(z, r/4)` lies in `B_{g_t}(x, r)`.
* `conclB_order_one`: **Lemma 9.15(b) at order `(1, 0)`, `τ = r²`**, from `HypB` and the
  interior regularity of the times `(t - r², t]`, with the constant
  `gradConstBCompact n` depending only on `n`; no completeness, any `n ≥ 0`.
* `Lemma915bInteriorAt m₁ m₂`: the corrected statement `Lemma915bAt m₁ m₂` restricted to
  `τ = r²` and interior regular times `(t - r², t]`. `Lemma915bAt` implies it. That
  implication is vacuous at total order `≥ 5`, where `Lemma915bAt` is false through its `τ < r²`
  data conjunct (paper level, V-915); `Lemma915bInteriorAt` itself is unaffected. The module
  also gives `lemma915bInteriorAt_one_zero`: it holds at order `(1, 0)`, uniformly over
  manifolds modelled on `ℝⁿ`, for every `n ≥ 0`.
* `conclB_order_one_of_isRicciFlowOn`: the same for a smooth Ricci flow `IsRicciFlowOn g J`
  through the bridge `IsRicciFlowOn.isSolutionOn_closed`, on any closed slab `[c, d] ⊆ J` with
  `c < t - r²` and `t < d`.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.HeatGradient
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Bamler.StdParabolic

section Capture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- **Ball capture at any radius.** Suppose `|Rm| ≤ r⁻²` on `P(x; r, -r²)` and the closed ball
`B̄_{g_t}(y, R₀)` lies in `B_{g_t}(x, r)`. If `d_{g_s}(y, z) < e^{-n²} R₀` for some
`s ∈ [t - r², t]`, then `d_{g_t}(y, z) < R₀`. -/
theorem flow_dist_lt_of_ball_subset {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn S) {x y z : M} {t s r R₀ : ℝ} (hr : 0 < r) (hR₀ : 0 < R₀)
    (hcarrier : Icc (t - r ^ 2) t ⊆ D.carrier) (hregular : Ioo (t - r ^ 2) t ⊆ D.regular)
    (hcurv : ∀ p ∈ parabolicNbhd S.base.metric x t r (-(r ^ 2)),
      curvDerivNorm 0 (S.base.metric p.1) p.2 ≤ (r ^ 2)⁻¹)
    (hs : s ∈ Icc (t - r ^ 2) t)
    (hsub : ∀ w, riemannianEDistOf (S.base.metric t) y w ≤ ENNReal.ofReal R₀ →
      riemannianEDistOf (S.base.metric t) x w < ENNReal.ofReal r)
    (hz : riemannianEDistOf (S.base.metric s) y z <
      ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) ^ 2) * R₀)) :
    riemannianEDistOf (S.base.metric t) y z < ENNReal.ofReal R₀ := by
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  set c : ℝ := Real.exp (-n ^ 2) with hcdef
  have hc : 0 < c := Real.exp_pos _
  have ht : t ∈ Icc (t - r ^ 2) t := ⟨by nlinarith [sq_nonneg r], le_rfl⟩
  have hwin : uIcc t (t + -(r ^ 2)) = Icc (t - r ^ 2) t := by
    rw [uIcc_of_ge (by nlinarith [sq_nonneg r])]; ring_nf
  have hbound : ∀ w : M, riemannianEDistOf (S.base.metric t) y w ≤ ENNReal.ofReal R₀ →
      ∀ v : TangentSpace I w,
        c ^ 2 * (S.base.metric t).inner w v v ≤ (S.base.metric s).inner w v v := by
    intro w hw v
    have hxw := hsub w hw
    have hRm : ∀ s' ∈ Icc (t - r ^ 2) t,
        normSq0S (S.base.metric s') w 4 (S.base.rm04 s' w) ≤ ((r ^ 2)⁻¹) ^ 2 := by
      intro s' hs'
      have h1 := hcurv (s', w) ⟨by rw [hwin]; exact hs', hxw⟩
      have h0 : 0 ≤ curvDerivNormSq 0 (S.base.metric s') w := normSq0S_nonneg _ _ _ _
      have h2 : curvDerivNormSq 0 (S.base.metric s') w ≤ ((r ^ 2)⁻¹) ^ 2 := by
        rw [← Real.sq_sqrt h0]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      exact h2
    have hcmp := (metric_inner_exp_bounds_of_curvature_bound S hS hcarrier hregular w hRm
      hs ht v).1
    have hsqrt : Real.sqrt (((r ^ 2)⁻¹) ^ 2) = (r ^ 2)⁻¹ :=
      Real.sqrt_sq (inv_nonneg.mpr (sq_nonneg r))
    have habs : |s - t| ≤ r ^ 2 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
    have harg : 2 * n ^ 2 * Real.sqrt (((r ^ 2)⁻¹) ^ 2) * |s - t| ≤ 2 * n ^ 2 := by
      rw [hsqrt]
      have hr2 : 0 < r ^ 2 := pow_pos hr 2
      have : (r ^ 2)⁻¹ * |s - t| ≤ 1 := by
        rw [inv_mul_le_iff₀ hr2]; linarith
      have hn : 0 ≤ 2 * n ^ 2 := by positivity
      nlinarith
    have hc2 : c ^ 2 ≤ Real.exp (-(2 * n ^ 2 * Real.sqrt (((r ^ 2)⁻¹) ^ 2) * |s - t|)) := by
      rw [hcdef, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    exact (mul_le_mul_of_nonneg_right hc2 (metric_inner_self_nonneg _ w v)).trans hcmp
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

end Capture

section Proved

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The first-derivative Shi constant `shiGradConst n`: `|∇Rm| ≤ shiGradConst n · r⁻³` on
`[t - r²/2, t]` under `|Rm| ≤ r⁻²` on `[t - r², t]`, from DifferentialGeometry's
`shi_curvDerivNorm_on_terminal_ball` with terminal balls of radius `r/4`. -/
def shiGradConst (d : ℕ) : ℝ :=
  2 * shiLocalUniformBound d 1 (1 / 4)
    (1 / (64 * Real.exp ((d : ℝ) ^ 2) * Real.exp ((d : ℝ) ^ 2 / 4)))

theorem shiGradConst_nonneg (d : ℕ) : 0 ≤ shiGradConst d :=
  mul_nonneg zero_le_two (shiLocalUniformBound_nonneg _ _ _ _)

/-- **Shi's first-derivative bound at a point, from a relatively compact ball.** Suppose
`|Rm| ≤ r⁻²` on `P(x; r, -r²)`, whose times are flow times, interior on `(t - r², t)`, and
`B_{g_t}(x, r)` is relatively compact. If the terminal ball `B̄_{g_t}(z, r/4)` lies in
`B_{g_t}(x, r)`, then `|∇Rm|(s, z) ≤ shiGradConst n · r⁻³` for `s ∈ [t - r²/2, t]`. -/
theorem curvDerivNorm_one_le_of_closedBall_subset {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S) {x z : M} {t r s : ℝ}
    (hr : 0 < r) (hcarrier : Icc (t - r ^ 2) t ⊆ D.carrier)
    (hregular : Ioo (t - r ^ 2) t ⊆ D.regular)
    (hcurv : ∀ p ∈ parabolicNbhd S.base.metric x t r (-(r ^ 2)),
      curvDerivNorm 0 (S.base.metric p.1) p.2 ≤ (r ^ 2)⁻¹)
    (hcomp : IsCompact
      (closure {y | riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal r}))
    (hz : ∀ w, riemannianEDistOf (S.base.metric t) z w ≤ ENNReal.ofReal (r / 4) →
      riemannianEDistOf (S.base.metric t) x w < ENNReal.ofReal r)
    (hs : s ∈ Icc (t - r ^ 2 / 2) t) :
    curvDerivNorm 1 (S.base.metric s) z ≤ shiGradConst (Module.finrank ℝ E) / r ^ 3 := by
  have hwin : uIcc t (t + -(r ^ 2)) = Icc (t - r ^ 2) t := by
    rw [uIcc_of_ge (by nlinarith [sq_nonneg r])]; ring_nf
  have hcpt : IsCompact (riemannianClosedBallOf (S.base.metric t) z (r / 4)) :=
    hcomp.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
      (fun w hw => subset_closure (hz w hw))
  have hcurv' : ∀ s ∈ Icc (t - r ^ 2) t,
      ∀ y ∈ riemannianClosedBallOf (S.base.metric t) z (r / 4),
        curvDerivNormSq 0 (S.base.metric s) y ≤ ((r ^ 2)⁻¹) ^ 2 := by
    intro s' hs' y hy
    have h1 := hcurv (s', y) ⟨by rw [hwin]; exact hs', hz y hy⟩
    have h0 : 0 ≤ curvDerivNormSq 0 (S.base.metric s') y := normSq0S_nonneg _ _ _ _
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hs' : s ∈ Icc ((t - r ^ 2 + t) / 2) t := ⟨by linarith [hs.1], hs.2⟩
  have h := shi_curvDerivNorm_on_terminal_ball S hS (a := t - r ^ 2) (b := t) (K := (r ^ 2)⁻¹)
    (R := r / 4) (by nlinarith) (by positivity) (by positivity) hcarrier hregular z hcpt hcurv'
    1 s hs' z (by
      change riemannianEDistOf (S.base.metric t) z z ≤ _
      rw [riemannianEDistOf_self]; exact bot_le)
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  have h1 : t - (t - r ^ 2) = r ^ 2 := by ring
  have h2 : (r ^ 2)⁻¹ * (r ^ 2 / 4) = 1 / 4 := by field_simp
  have h3 : n ^ 2 * (r ^ 2)⁻¹ * r ^ 2 = n ^ 2 := by field_simp
  have h4 : n ^ 2 * (r ^ 2)⁻¹ * (r ^ 2 / 4) = n ^ 2 / 4 := by field_simp
  have h5 : Real.sqrt (r ^ 2)⁻¹ = r⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
  have h6 : Real.sqrt (r ^ 2 / 4) = r / 2 := by
    rw [show r ^ 2 / 4 = (r / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [h1, h2, h3, h4, h5, h6, pow_one] at h
  have h7 : r / 4 / (4 * Real.exp (n ^ 2)) * r⁻¹ / (4 * Real.exp (n ^ 2 / 4)) =
      1 / (64 * Real.exp (n ^ 2) * Real.exp (n ^ 2 / 4)) := by
    field_simp; ring
  rw [h7] at h
  refine h.trans (le_of_eq ?_)
  unfold shiGradConst
  field_simp
  ring

/-- The first-derivative curvature constant at the covering scale `ρ = e^{-n²} r / 16`:
`|∇Rm| ≤ shiGradConstScaled n · ρ⁻³`. -/
def shiGradConstScaled (d : ℕ) : ℝ := shiGradConst d * (Real.exp (-(d : ℝ) ^ 2) / 16) ^ 3

theorem shiGradConstScaled_nonneg (d : ℕ) : 0 ≤ shiGradConstScaled d :=
  mul_nonneg (shiGradConst_nonneg d) (by positivity)

/-- The constant of Lemma 9.15(b) at order `(1, 0)` without completeness, in dimension `n`:
`16 e^{n²} (compactBallConst n (shiGradConstScaled n))^{1/2}`. -/
def gradConstBCompact (d : ℕ) : ℝ :=
  16 * Real.exp ((d : ℝ) ^ 2) * Real.sqrt (compactBallConst d (shiGradConstScaled d))

theorem gradConstBCompact_pos (d : ℕ) : 0 < gradConstBCompact d := by
  unfold gradConstBCompact
  have := compactBallConst_pos d (shiGradConstScaled_nonneg d)
  positivity

/-- **Lemma 9.15(b) at order `(1, 0)` in the interior case `τ = r²`, without completeness.**

Under `HypB` with `τ = r²` (in particular `B_{g_t}(x, r)` relatively compact), if the times
`(t - r², t]` are interior times of the flow and of the solution, then `|∇u| ≤ C₁(n) A r⁻¹` on
`P(x; r/2, -r²/4)`, with `C₁(n) = gradConstBCompact n` depending only on `n`. No time slice
needs to be complete, and `n = 0` is allowed. (The volume constant `α` is not used.) -/
theorem conclB_order_one {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn S) {Du : RealTimeInterval} {u : ℝ → M → ℝ} {x : M} {t r A α : ℝ}
    (h : HypB S Du u x t r (r ^ 2) A α)
    (hreg : Ioc (t - r ^ 2) t ⊆ D.regular) (hregu : Ioc (t - r ^ 2) t ⊆ Du.regular) :
    ConclB S u x t r (r ^ 2) A (gradConstBCompact (Module.finrank ℝ E)) 1 0 := by
  have hr := h.r_pos
  have hA := h.bound_nonneg
  set n := Module.finrank ℝ E with hn
  set c : ℝ := Real.exp (-(n : ℝ) ^ 2) with hcdef
  have hc : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := by
    rw [hcdef]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (n : ℝ)])
  set L : ℝ := Real.exp ((n : ℝ) ^ 2) with hLdef
  have hcL : c * L = 1 := by rw [hcdef, hLdef, ← Real.exp_add]; simp
  set ρ : ℝ := c * r / 16 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρr : ρ ≤ r / 16 := by rw [hρdef]; nlinarith
  set H₁ := shiGradConstScaled n with hH₁def
  have hH₁ : 0 ≤ H₁ := shiGradConstScaled_nonneg n
  obtain ⟨hθ, hθ1, -⟩ := compactBallTheta_spec n hH₁
  set θ := compactBallTheta n H₁ with hθdef
  set C := compactBallConst n H₁ with hCdef
  have hC : 0 < C := compactBallConst_pos n hH₁
  have hwin : uIcc t (t + -(r ^ 2)) = Icc (t - r ^ 2) t := by
    rw [uIcc_of_ge (by nlinarith [sq_nonneg r])]; ring_nf
  have key : ∀ p ∈ parabolicNbhd S.base.metric x t (r / 2) (-min (r ^ 2) (r ^ 2 / 4)),
      mixedDerivNorm S.base.metric 1 0 u p.1 p.2 ≤
        gradConstBCompact n * A * r ^ (-((1 + 2 * 0 : ℕ) : ℤ)) := by
    rintro ⟨q, y⟩ ⟨hq, hy⟩
    have hmin : min (r ^ 2) (r ^ 2 / 4) = r ^ 2 / 4 := min_eq_right (by nlinarith)
    rw [hmin, uIcc_of_ge (by nlinarith)] at hq
    change q ∈ Icc (t + -(r ^ 2 / 4)) t at hq
    change riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal (r / 2) at hy
    have hqwin : q ∈ Icc (t - r ^ 2) t := ⟨by nlinarith [hq.1], hq.2⟩
    have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u q) := h.heat.sliceSmooth q (h.heat_carrier hqwin)
    simp only [mixedDerivNorm, iteratedDeriv_zero]
    rw [funDerivNorm_one _ hsm]
    have hpow : r ^ (-((1 + 2 * 0 : ℕ) : ℤ)) = r⁻¹ := by norm_num
    have hK0 : 0 ≤ gradConstBCompact n * A * r⁻¹ :=
      mul_nonneg (mul_nonneg (gradConstBCompact_pos n).le hA) (inv_nonneg.mpr hr.le)
    rw [hpow, Real.sqrt_le_left hK0]
    set G := gradNormSq (S.base.metric q) (u q) y with hG
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · -- dimension zero: every gradient vanishes
      have hzero : gradientFun (S.base.metric q) (u q) y = 0 :=
        (finrank_zero_iff_forall_zero.1 hn0) _
      have hG0 : G = 0 := by
        rw [hG, gradNormSq, hzero, map_zero]
      rw [hG0]
      positivity
    · have : NeZero n := ⟨hnpos.ne'⟩
      set a := q - θ * ρ ^ 2 with hadef
      have hθρ : θ * ρ ^ 2 ≤ r ^ 2 / 256 := by
        have h1 : θ * ρ ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg ρ]
        have h2 : ρ ^ 2 ≤ (r / 16) ^ 2 := pow_le_pow_left₀ hρ.le hρr 2
        nlinarith
      have hwin1 : Icc a q ⊆ Icc (t - r ^ 2 / 2) t := fun s hs =>
        ⟨by nlinarith [hs.1, hq.1], hs.2.trans hq.2⟩
      have hwin2 : Icc a q ⊆ Ioc (t - r ^ 2) t := fun s hs =>
        ⟨by nlinarith [hs.1, hq.1], hs.2.trans hq.2⟩
      have hwin3 : Icc a q ⊆ Icc (t - r ^ 2) t := fun s hs =>
        ⟨(hwin2 hs).1.le, (hwin2 hs).2⟩
      have haq : a ∈ Icc a q := ⟨le_rfl, by rw [hadef]; nlinarith [sq_nonneg ρ]⟩
      -- the closed ball lies in `B_{g_t}(y, r/8) ⊆ B_{g_t}(x, 5r/8)`
      have hcap : ∀ z ∈ riemannianClosedBallOf (S.base.metric a) y ρ,
          riemannianEDistOf (S.base.metric t) y z < ENNReal.ofReal (r / 8) := by
        intro z hz
        refine flow_dist_lt_of_ball_subset hS hr (by positivity) h.carrier h.regular
          h.curvature (hwin3 haq) (fun w hw => ?_) ?_
        · calc riemannianEDistOf (S.base.metric t) x w
              ≤ riemannianEDistOf (S.base.metric t) x y +
                  riemannianEDistOf (S.base.metric t) y w := riemannianEDistOf_triangle _ x y w
            _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 8) :=
                ENNReal.add_lt_add_of_lt_of_le
                  (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw) hy hw
            _ = ENNReal.ofReal (5 * r / 8) := by
                rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
            _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith)
        · refine (show riemannianEDistOf (S.base.metric a) y z ≤ ENNReal.ofReal ρ from hz).trans_lt
            ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
          rw [← hcdef, hρdef]
          nlinarith
      have hxz : ∀ z ∈ riemannianClosedBallOf (S.base.metric a) y ρ,
          riemannianEDistOf (S.base.metric t) x z < ENNReal.ofReal (5 * r / 8) := by
        intro z hz
        calc riemannianEDistOf (S.base.metric t) x z
            ≤ riemannianEDistOf (S.base.metric t) x y +
                riemannianEDistOf (S.base.metric t) y z := riemannianEDistOf_triangle _ x y z
          _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 8) := ENNReal.add_lt_add hy (hcap z hz)
          _ = ENNReal.ofReal (5 * r / 8) := by
              rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
      have hxzr : ∀ z ∈ riemannianClosedBallOf (S.base.metric a) y ρ,
          riemannianEDistOf (S.base.metric t) x z < ENNReal.ofReal r := fun z hz =>
        (hxz z hz).trans_le (ENNReal.ofReal_le_ofReal (by linarith))
      have hball : IsCompact (riemannianClosedBallOf (S.base.metric a) y ρ) :=
        h.isCompact_closure.of_isClosed_subset
          (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
          (fun z hz => subset_closure (hxzr z hz))
      have hmemP : ∀ s ∈ Icc a q, ∀ z ∈ riemannianClosedBallOf (S.base.metric a) y ρ,
          (s, z) ∈ parabolicNbhd S.base.metric x t r (-(r ^ 2)) := fun s hs z hz =>
        ⟨by rw [hwin]; exact hwin3 hs, hxzr z hz⟩
      have hcurvρ : ∀ s ∈ Icc a q, ∀ z ∈ riemannianClosedBallOf (S.base.metric a) y ρ,
          curvDerivNorm 0 (S.base.metric s) z ≤ (ρ ^ 2)⁻¹ := fun s hs z hz =>
        (h.curvature (s, z) (hmemP s hs z hz)).trans
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le (by linarith) 2))
      have hshiρ : ∀ s ∈ Icc a q, ∀ z ∈ riemannianClosedBallOf (S.base.metric a) y ρ,
          curvDerivNorm 1 (S.base.metric s) z ≤ H₁ / ρ ^ 3 := by
        intro s hs z hz
        have hb := curvDerivNorm_one_le_of_closedBall_subset hS hr h.carrier h.regular
          h.curvature h.isCompact_closure (z := z) (fun w hw => ?_) (hwin1 hs)
        · refine hb.trans (le_of_eq ?_)
          rw [hH₁def, shiGradConstScaled, hρdef, ← hcdef]
          field_simp
          ring
        · calc riemannianEDistOf (S.base.metric t) x w
              ≤ riemannianEDistOf (S.base.metric t) x z +
                  riemannianEDistOf (S.base.metric t) z w := riemannianEDistOf_triangle _ x z w
            _ < ENNReal.ofReal (5 * r / 8) + ENNReal.ofReal (r / 4) :=
                ENNReal.add_lt_add_of_lt_of_le
                  (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw) (hxz z hz) hw
            _ = ENNReal.ofReal (7 * r / 8) := by
                rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
            _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith)
      have huρ : ∀ s ∈ Icc a q, ∀ z ∈ riemannianClosedBallOf (S.base.metric a) y ρ,
          |u s z| ≤ A := fun s hs z hz => h.bound (s, z) (hmemP s hs z hz)
      have hest := heat_gradNormSq_le_of_compactBall hS hρ hH₁
        (fun s hs => hreg (hwin2 hs)) y hball hcurvρ hshiρ h.heat
        (fun s hs => hregu (hwin2 hs)) hA huρ
      change ρ ^ 2 * G ≤ C * A ^ 2 at hest
      have hG0 : 0 ≤ G := metric_inner_self_nonneg _ y _
      have hs2 : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
      have hsq : (gradConstBCompact n * A * r⁻¹) ^ 2 = 256 * L ^ 2 * C * A ^ 2 / r ^ 2 := by
        calc (gradConstBCompact n * A * r⁻¹) ^ 2 =
              256 * L ^ 2 * Real.sqrt C ^ 2 * A ^ 2 / r ^ 2 := by
              rw [gradConstBCompact, ← hLdef, ← hH₁def, ← hCdef]; field_simp; ring
          _ = 256 * L ^ 2 * C * A ^ 2 / r ^ 2 := by rw [hs2]
      have hρL : ρ ^ 2 * (256 * L ^ 2 / r ^ 2) = 1 := by
        rw [hρdef]
        field_simp
        nlinarith [hcL]
      rw [hsq]
      calc G = ρ ^ 2 * G * (256 * L ^ 2 / r ^ 2) := by
            rw [mul_comm (ρ ^ 2) G, mul_assoc, hρL, mul_one]
        _ ≤ C * A ^ 2 * (256 * L ^ 2 / r ^ 2) :=
            mul_le_mul_of_nonneg_right hest (by positivity)
        _ = 256 * L ^ 2 * C * A ^ 2 / r ^ 2 := by ring
  refine ⟨fun _ => key, fun K hK p hp => ?_⟩
  have hsum := sum_dataBound_nonneg (S := S) (u := u) (τ := r ^ 2) hr _ hK
  have := mul_nonneg (gradConstBCompact_pos n).le hsum
  linarith [key p hp]

end Proved

section RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- **Lemma 9.15(b) at order `(1, 0)` for a smooth Ricci flow `IsRicciFlowOn g J`.** Let
`[c, d] ⊆ J` with `c ≤ t - r² ≤ t < d`, so that the times `(t - r², t]` are regular times of
the DifferentialGeometry solution `toSolutionOn g (closed c d)` given by the bridge
`IsRicciFlowOn.isSolutionOn_closed`. Under `HypB` for this solution and interior regularity of
the heat solution on `(t - r², t]`, `|∇u| ≤ gradConstBCompact n · A r⁻¹` on
`P(x; r/2, -r²/4)`. No time slice needs to be complete. -/
theorem conclB_order_one_of_isRicciFlowOn {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g J) {c d : ℝ} (hcd : c < d) (hsub : Icc c d ⊆ J)
    {Du : RealTimeInterval} {u : ℝ → M → ℝ} {x : M} {t r A α : ℝ}
    (h : HypB (toSolutionOn g (RealTimeInterval.closed c d hcd.le)) Du u x t r (r ^ 2) A α)
    (hc : c ≤ t - r ^ 2) (hd : t < d) (hregu : Ioc (t - r ^ 2) t ⊆ Du.regular) :
    ConclB (toSolutionOn g (RealTimeInterval.closed c d hcd.le)) u x t r (r ^ 2) A
      (gradConstBCompact (Module.finrank ℝ E)) 1 0 :=
  conclB_order_one (hg.isSolutionOn_closed hcd hsub) h
    (fun _ hs => ⟨hc.trans_lt hs.1, hs.2.trans_lt hd⟩) hregu

end RicciFlow

universe u

/-- **Journal Lemma 9.15(b), corrected statement, at order `(m₁, m₂)`, interior case.** As
`Lemma915bAt m₁ m₂`, restricted to `τ = r²` and to solutions whose times `(t - r², t]` are
interior times of the flow and of the solution (Bamler allows `t = sup I`; gap G7).
`Lemma915bAt` itself is false at total order `≥ 5` through its `τ < r²` data conjunct
(paper level, V-915). This `τ = r²` restriction is not affected. -/
def Lemma915bInteriorAt (m₁ m₂ : ℕ) : Prop :=
  ∀ (n : ℕ) (α : ℝ), 0 < α → ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (D : RealTimeInterval) (S : SolutionOn (I := 𝓡 n) (M := M) D),
    IsSolutionOn S → ∀ (Du : RealTimeInterval) (u : ℝ → M → ℝ) (x : M) (t r A : ℝ),
      HypB S Du u x t r (r ^ 2) A α → Ioc (t - r ^ 2) t ⊆ D.regular →
        Ioc (t - r ^ 2) t ⊆ Du.regular → ConclB S u x t r (r ^ 2) A C m₁ m₂

/-- The full Lemma 9.15(b) at an order implies its interior case. -/
theorem Lemma915bAt.lemma915bInteriorAt {m₁ m₂ : ℕ} (h : Lemma915bAt.{u} m₁ m₂) :
    Lemma915bInteriorAt.{u} m₁ m₂ := by
  intro n α hα
  obtain ⟨C, hC⟩ := h n α hα
  exact ⟨C, fun M _ _ _ _ _ D S hS Du u x t r A hB _ _ => hC M D S hS Du u x t r (r ^ 2) A hB⟩

/-- **Lemma 9.15(b) holds at order `(1, 0)` in the interior case**, with the constant
`gradConstBCompact n` depending only on `n`, in every dimension `n ≥ 0`, with no completeness
hypothesis. -/
theorem lemma915bInteriorAt_one_zero : Lemma915bInteriorAt.{u} 1 0 := by
  intro n α _
  refine ⟨gradConstBCompact n, ?_⟩
  intro M _ _ _ _ _ D S hS Du u x t r A h hreg hregu
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have h1 := conclB_order_one hS h hreg hregu
  rwa [hfin] at h1

end Bamler.StdParabolic
