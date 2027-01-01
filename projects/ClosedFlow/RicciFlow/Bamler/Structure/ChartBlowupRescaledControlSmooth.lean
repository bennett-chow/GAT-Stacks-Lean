/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartBlowupRescaledControlMass

/-! # Smoothness of the rescaled densities, and the assembly

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5317–5325, step A1.

* `eventually_contDiffOn_blowupRescaled`: the smoothness half of conjunct (J). For each `n`
  with `τ_n` small, `u_n(T, y) = τ_n^{m/2} v(t - τ_n T, Φ_n y)` is the composition of `v`,
  jointly smooth on `(t - 2 τ_n b, t - τ_n a / 2) × M` (a conjugate heat solution on that
  window, which lies in `J` and before `t`), with the smooth map
  `(T, y) ↦ (t - τ_n T, e⁻¹(e(p) + √τ_n L⁻¹ y))` on `[a, b] × B(0, R)`.
* `ChartBlowupRescaledJetBoundStatement`: the remaining (bound) half of (J), a named child.
* `chartBlowupRescaledControl_of_jetBound_equation`: the frozen
  `ChartBlowupRescaledControlStatement` over the two children
  `ChartBlowupRescaledJetBoundStatement` and `ChartBlowupRescaledEquationStatement`, with (M)
  and (C) proved in `ChartBlowupRescaledControlMass.lean`.
* `chartKernelPointwiseGaussianU_of_jetBound_equation`: the composed chain to
  `ChartKernelPointwiseGaussianStatementU`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf borelSpace_borelOf)
open RicciFlow.Analysis.Heat.BlowUp (densityMeasure)
open scoped Topology ENNReal NNReal Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **Eventual smoothness of the rescaled densities on a cylinder.** -/
theorem eventually_contDiffOn_blowupRescaled {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {J : Set ℝ} {t : ℝ} (ht : J ∈ 𝓝 t) (p : M)
    {v : ℝ → M → ℝ} (hv : ∀ c ∈ J, ∀ d, c ≤ d → d < t → IsConjugateHeatOn g c d v)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) {τs : ℕ → ℝ}
    (hτs0 : ∀ n, 0 < τs n) (hτs : Tendsto τs atTop (𝓝 0)) {a b R : ℝ} (ha : 0 < a)
    (hab : a < b) : ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (blowupRescaled p L v t τs n)) (Icc a b ×ˢ ball 0 R) := by
  set e := extChartAt (𝓡 m) p with he
  obtain ⟨ε₀, hε₀, hε₀J⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := 𝓡 m) p) (e p)
    (mem_extChartAt_target p)
  set CL := ‖(L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖ with hCL
  set B := (CL + 1) * (|R| + 1) with hB
  have hB0 : 0 < B := by positivity
  have hsq : Tendsto (fun n => Real.sqrt (τs n) * B) atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto 0).comp hτs).mul_const B
    simpa using h
  have hτb : Tendsto (fun n => τs n * (2 * b)) atTop (𝓝 0) := by
    simpa using hτs.mul_const (2 * b)
  filter_upwards [hsq.eventually (gt_mem_nhds hr), hτb.eventually (gt_mem_nhds hε₀)]
    with n hn1 hn2
  have hτ := hτs0 n
  set c := t - τs n * (2 * b) with hc
  set d := t - τs n * a / 2 with hd
  have hcJ : c ∈ J := hε₀J (by
    rw [Metric.mem_ball, Real.dist_eq, hc, show t - τs n * (2 * b) - t = -(τs n * (2 * b)) by
      ring, abs_neg, abs_of_pos (mul_pos hτ (by linarith))]
    exact hn2)
  have hcd : c ≤ d := by rw [hc, hd]; nlinarith
  have hdt : d < t := by rw [hd]; nlinarith
  have hjs := (hv c hcJ d hcd hdt).jointSmooth
  set z : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun y => e p + Real.sqrt (τs n) • L.symm y with hz
  have hzt : MapsTo z (ball 0 R) e.target := by
    intro y hy
    apply hrt
    rw [Metric.mem_ball, dist_eq_norm, hz, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hy' : ‖y‖ ≤ |R| + 1 := by
      rw [mem_ball_zero_iff] at hy
      linarith [le_abs_self R]
    have h1 : ‖L.symm y‖ ≤ CL * ‖y‖ := by
      have := (L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).le_opNorm y
      simpa using this
    have h2 : CL * ‖y‖ ≤ B :=
      mul_le_mul (by linarith) hy' (norm_nonneg _) (by positivity)
    calc Real.sqrt (τs n) * ‖L.symm y‖ ≤ Real.sqrt (τs n) * B :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (Real.sqrt_nonneg _)
      _ < r := hn1
  have hzs : ContMDiff (𝓡 m) (𝓡 m) ∞ z := by
    have hzd : ContDiff ℝ ∞ z := by rw [hz]; fun_prop
    exact hzd.contMDiff
  have hΦ : ContMDiffOn (𝓡 m) (𝓡 m) ∞ (fun y => e.symm (z y)) (ball 0 R) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 m) p).comp hzs.contMDiffOn hzt
  have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin m) => (t - τs n * q.1, e.symm (z q.2)))
      (Icc a b ×ˢ ball 0 R) :=
    (contMDiffOn_const.sub (contMDiffOn_const.mul contMDiffOn_fst)).prodMk
      (hΦ.comp contMDiffOn_snd fun _ hq => hq.2)
  have h := hjs.comp hmap fun q hq => by
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · rw [hc]; nlinarith [hq.1.2]
    · rw [hd]; nlinarith [hq.1.1]
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact contDiffOn_const.mul h.contDiffOn

/-- **Child (bound half of (J)): eventually bounded mixed jets of the rescaled densities.**
Under the hypotheses of `ChartBlowupRescaledControlStatement`, on each cylinder
`[a, b] × B̄(0, R)`, `a > 0`, the mixed jets `∂_y^j ∂_T^k u_n` (time derivatives within
`[a, b]`) are eventually bounded uniformly in `n`.

*Why true.* `u_n` solves `∂_T u = Δ_{G_n} u + c_n u` with `G_n(T, y)` the coordinate metric of
`τ_n⁻¹ Φ_n^* g(t - τ_n T)` and `c_n = τ_n · (1/2) tr ∂_t g` at `(t - τ_n T, Φ_n y)`; since
`Φ_n(y) = e⁻¹(e(p) + √τ_n L⁻¹ y)`, `G_n(T, y) = G(t - τ_n T, e(p) + √τ_n L⁻¹ y)(L⁻¹ ·, L⁻¹ ·)`
with `G` the smooth chart Gram form, so `G_n → δ` and `c_n → 0` with all derivatives bounded
uniformly in `n` on compacta. The ball masses are bounded (proved conjunct (M)), and the proved
Euclidean interior estimate `euclideanParabolicInterior` (Moser's `L¹ ⇒ L^∞` bound and the
higher interior estimates, constants depending only on the coefficient bounds) gives uniform
bounds on every derivative on a slightly smaller cylinder; mixed jets within `[a, b]` are
components of full jets on an open cylinder containing `[a, b] × B̄(0, R)`. -/
def ChartBlowupRescaledJetBoundStatement : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (J : Set ℝ),
    J.OrdConnected → RicciFlow.Geometry.IsRicciFlowOn g J → ∀ t : ℝ, J ∈ 𝓝 t →
    ∀ (p : M) (v : ℝ → M → ℝ),
    (∀ c ∈ J, ∀ d, c ≤ d → d < t → IsConjugateHeatOn g c d v) →
    (∀ s ∈ J, s < t → ∀ y, 0 ≤ v s y) →
    (∀ s ∈ J, s < t → densityMeasure g v s univ ≤ 1) →
    (∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ s ∈ J, t - τ₀ < s → s < t →
      1 - ENNReal.ofReal ε ≤
        densityMeasure g v s (riemannianBallOf (g s) p (D * Real.sqrt (t - s)))) →
    ∀ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
    (∀ w : EuclideanSpace ℝ (Fin m), ‖L w‖ ^ 2 = (g t).inner p w w) →
    ∀ τs : ℕ → ℝ, (∀ n, 0 < τs n) → Tendsto τs atTop (𝓝 0) →
      (∀ a b R : ℝ, 0 < a → a < b → ∀ k j : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ T ∈ Icc a b, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
          ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin k
            (fun s => blowupRescaled p L v t τs n s y) (Icc a b) T) x‖ ≤ C)

/-- **(J) over its bound half**: the smoothness half is proved. -/
theorem chartBlowupRescaledJet_of_jetBound (hB : ChartBlowupRescaledJetBoundStatement.{u}) :
    ChartBlowupRescaledJetStatement.{u} := by
  intro m hm M _ _ _ _ _ g J hJc hRF t ht p v hv hv0 hmass hconc L hL τs hτs0 hτs
  exact ⟨fun a b R ha hab =>
      eventually_contDiffOn_blowupRescaled ht p hv L hτs0 hτs ha hab,
    hB m hm g J hJc hRF t ht p v hv hv0 hmass hconc L hL τs hτs0 hτs⟩

/-- **Headline: the chart control of the rescaled densities over the jet-bound and equation
children.** (M) and (C) and the smoothness half of (J) are proved. -/
theorem chartBlowupRescaledControl_of_jetBound_equation
    (hB : ChartBlowupRescaledJetBoundStatement.{u})
    (hE : ChartBlowupRescaledEquationStatement.{u}) :
    ChartBlowupRescaledControlStatement.{u} :=
  chartBlowupRescaledControl_of_children (chartBlowupRescaledJet_of_jetBound hB) hE
    chartBlowupRescaledMass chartBlowupRescaledConcentration

/-- **Headline: the universe-polymorphic pointwise Gaussian asymptotics over the jet-bound and
equation children.** -/
theorem chartKernelPointwiseGaussianU_of_jetBound_equation
    (hB : ChartBlowupRescaledJetBoundStatement.{u})
    (hE : ChartBlowupRescaledEquationStatement.{u}) :
    ChartKernelPointwiseGaussianStatementU.{u} :=
  chartKernelPointwiseGaussianU_of_children
    (chartBlowupCompactness_of_rescaledControl
      (chartBlowupRescaledControl_of_jetBound_equation hB hE))

end RicciFlow.Bamler.Structure
