/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartKernelPointwiseGaussian
import RicciFlow.Analysis.Heat.BlowUpChartDistance

/-! # Rescaled uniform Gaussian convergence over a blow-up chart

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5317–5325. We prove `ChartKernelRescaledGaussianStatement` (from
`ChartKernelPointwiseGaussian.lean`) over two children that share one concrete blow-up chart.

Let `e = extChartAt (𝓡 m) p` and let `L : ℝ^m ≃L ℝ^m` be an isometry from `g_t(p)` (in the
coordinates of the preferred chart at `p`) onto the Euclidean norm, `‖L v‖² = g_t(p)(v, v)`.
The **blow-up chart** at scale `τ` is `Φ_τ(y) = e⁻¹(e(p) + √τ L⁻¹ y)` (`blowupChart`).

* `ChartBlowupDistanceStatement` (geometry): for small `τ`, every `q ∈ B_{g_{t-τ}}(p, R√τ)`
  is `Φ_τ(y)` with `‖y‖ ≤ R + 1` and `|d_{g_{t-τ}}(p, q)/√τ - ‖y‖| ≤ δ`. It mentions no
  solution.
* `ChartBlowupGaussianConvergenceStatement` (analysis): `τ^{m/2} v_{t-τ} ∘ Φ_τ → G(‖·‖)`
  uniformly on every closed ball, `G = gaussProfile m`. This is the parabolic blow-up with the
  Widder identification of the limit.

Proved here: the existence of `L` (`exists_blowupIsometry`) and the assembly
`chartKernelRescaledGaussian_of_children`, by uniform continuity of `G` on a compact interval.
The headline `chartKernelPointwiseGaussian_of_blowup_children` proves the frozen
`ChartKernelPointwiseGaussianStatement`, and `chartKernelPointwiseGaussianU_of_blowup_children`
its universe-polymorphic sibling.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf borelSpace_borelOf)
open RicciFlow.Analysis.Heat.BlowUp (densityMeasure)
open scoped Topology ENNReal NNReal Manifold ContDiff RealInnerProductSpace

universe u

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **The blow-up chart** `Φ_τ(y) = e⁻¹(e(p) + √τ L⁻¹ y)`, `e = extChartAt (𝓡 m) p`. -/
def blowupChart {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (τ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : M :=
  (extChartAt (𝓡 m) p).symm (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y)

/-- **Child (geometry): the blow-up chart covers the rescaled ball almost isometrically.**
For an `m`-dimensional smooth Ricci flow `g` on a neighbourhood `J` of `t` (only the continuity
of `g` near `t` and the smoothness of `g_t` matter), `p ∈ M` and `L` with
`‖L v‖² = g_t(p)(v, v)`: for all `R`, `δ > 0` and small `τ > 0`, every
`q ∈ B_{g_{t-τ}}(p, R√τ)` is `Φ_τ(y)` for some `y` with `‖y‖ ≤ R + 1` and
`|d_{g_{t-τ}}(p, q)/√τ - ‖y‖| ≤ δ`.

*Why true.* Take `y = L(e(q) - e(p))/√τ`; then `Φ_τ(y) = q` as soon as `q` lies in the chart
source. Near `p` and for `s` near `t`, the chart Gram forms of `g_s` are within a factor
`κ^{±2}` of `‖L ·‖²`, `κ → 1` (continuity of `g` in space and time); the escape argument
(`riemannianEDistOf_chart_escape`) keeps small `g_s`-balls about `p` in the chart region and
gives `d ≥ κ ‖L(e q - e p)‖`, and the straight chart segment gives `d ≤ κ⁻¹ ‖L(e q - e p)‖`.
So `‖y‖` and `d/√τ < R` differ by at most `(κ⁻¹ - κ)(R + 1)`. For `R ≤ 0` the ball is empty.
Non-vacuous: flat `ℝ^m` with `L = id`, where `d/√τ = ‖y‖`. -/
def ChartBlowupDistanceStatement : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (J : Set ℝ),
    RicciFlow.Geometry.IsRicciFlowOn g J → ∀ t : ℝ, J ∈ 𝓝 t → ∀ (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
    (∀ w : EuclideanSpace ℝ (Fin m), ‖L w‖ ^ 2 = (g t).inner p w w) →
    ∀ R δ : ℝ, 0 < δ → ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₁ →
      ∀ q ∈ riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ),
        ∃ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ R + 1 ∧ blowupChart p L τ y = q ∧
          |(riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ - ‖y‖| ≤ δ

/-- **Child (analysis): the rescaled densities converge to the Gaussian in the blow-up chart.**
Under the hypotheses of `ChartKernelPointwiseGaussianStatement` (`M : Type u`) and for `L` with
`‖L v‖² = g_t(p)(v, v)`: for all `R`, `δ > 0` and small `τ > 0`,
`|τ^{m/2} v_{t-τ}(Φ_τ(y)) - G(‖y‖)| ≤ δ` for `‖y‖ ≤ R`.

*Why true.* `u_τ(σ, y) = τ^{m/2} v(t + τσ, Φ_τ(y))` solves the conjugate heat equation of the
rescaled flow `τ⁻¹ Φ_τ^* g(t + τσ)`, which converges locally smoothly on `(-∞, 0] × ℝ^m` to the
Euclidean metric (smoothness of `g` near `(p, t)` and the choice of `L`). The local mean value
inequality with mass `≤ 1` bounds `u_τ` on compacta of `(-∞, 0) × ℝ^m`, interior estimates give
local `C^∞` subconvergence, and the limit `w` is a nonnegative solution of `-∂_σ w = Δ w` with
mass `≤ 1` (Fatou) that inherits the concentration
`∫_{B(0, D√(-σ))} w(σ) ≥ 1 - ε`. So `w` has mass `1` and trace `δ_0` at `σ = 0`, and Widder
(`eq_heatKernel_of_probability_trace`) gives `w(-1, ·) = G(‖·‖)`. All subsequential limits
agree, so the family converges uniformly on `{-1} × B̄(0, R)`. Everything is local near `p`;
no completeness is used. Non-vacuous: flat `ℝ^m`, `L = id`, the backward Gaussian kernel. -/
def ChartBlowupGaussianConvergenceStatement : Prop :=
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
    ∀ R δ : ℝ, 0 < δ → ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₁ →
      ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ R →
        |τ ^ ((m : ℝ) / 2) * v (t - τ) (blowupChart p L τ y) - gaussProfile m ‖y‖| ≤ δ

/-! ## The isometry `L` -/

/-- **An isometry from `g(p)` onto the Euclidean norm** in the coordinates of the preferred
chart: `‖L w‖² = g(p)(w, w)`. -/
theorem exists_blowupIsometry {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 m) M) (p : M) :
    ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ w : EuclideanSpace ℝ (Fin m), ‖L w‖ ^ 2 = g.inner p w w := by
  let β : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin m)) :=
    LinearMap.mk₂ ℝ (fun u w => g.inner p u w)
      (fun u u' w => congrArg (· w) ((g.inner p).map_add u u'))
      (fun c u w => congrArg (· w) ((g.inner p).map_smul c u))
      (fun u w w' => (g.inner p u).map_add w w')
      (fun c u w => (g.inner p u).map_smul c w)
  obtain ⟨L₀, hL₀⟩ := RicciFlow.Analysis.Heat.BlowUp.exists_continuousLinearEquiv_inner_eq β
    (fun u w => g.symm p u w) (fun w hw => g.pos p w hw)
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (finrank_euclideanSpace_fin))
  refine ⟨L₀.trans e.toContinuousLinearEquiv, fun w => ?_⟩
  have h1 : ‖(L₀.trans e.toContinuousLinearEquiv) w‖ = ‖L₀ w‖ := e.norm_map (L₀ w)
  rw [h1, ← real_inner_self_eq_norm_sq, hL₀]
  rfl

/-! ## The assembly -/

/-- **Rescaled uniform Gaussian convergence over the two blow-up children.** -/
theorem chartKernelRescaledGaussian_of_children
    (hG : ChartBlowupDistanceStatement.{u})
    (hK : ChartBlowupGaussianConvergenceStatement.{u}) :
    ChartKernelRescaledGaussianStatement.{u} := by
  intro m hm M _ _ _ _ _ g J hJ hRF t ht p v hv hv0 hmass hconc R δ hδ
  obtain ⟨L, hL⟩ := exists_blowupIsometry (g t) p
  -- uniform continuity of `G` on `[0, R + 2]`
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := R + 2)).uniformContinuousOn_of_continuous
    (continuous_gaussProfile m).continuousOn
  obtain ⟨η, hη, hηG⟩ := Metric.uniformContinuousOn_iff.mp huc (δ / 2) (half_pos hδ)
  obtain ⟨τa, hτa, hKa⟩ :=
    hK m hm g J hJ hRF t ht p v hv hv0 hmass hconc L hL (R + 1) (δ / 2) (half_pos hδ)
  obtain ⟨τb, hτb, hGb⟩ :=
    hG m hm g J hRF t ht p L hL R (min (η / 2) 1) (lt_min (half_pos hη) one_pos)
  refine ⟨min τa τb, lt_min hτa hτb, fun τ hτ hτ₁ q hq => ?_⟩
  obtain ⟨y, hyR, hΦ, hdy⟩ := hGb τ hτ (hτ₁.trans_le (min_le_right _ _)) q hq
  have hK' := hKa τ hτ (hτ₁.trans_le (min_le_left _ _)) y hyR
  rw [hΦ] at hK'
  set r := (riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ with hr
  have hr0 : 0 ≤ r := div_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg _
  have hdy' := abs_le.mp hdy
  have hm1 : min (η / 2) 1 ≤ 1 := min_le_right _ _
  have hm2 : min (η / 2) 1 ≤ η / 2 := min_le_left _ _
  have hrI : r ∈ Icc (0 : ℝ) (R + 2) := ⟨hr0, by linarith⟩
  have hyI : ‖y‖ ∈ Icc (0 : ℝ) (R + 2) := ⟨hy0, by linarith⟩
  have hdist : dist r ‖y‖ < η := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hdy.trans hm2) (by linarith)
  have hGG := hηG r hrI ‖y‖ hyI hdist
  rw [Real.dist_eq] at hGG
  calc |τ ^ ((m : ℝ) / 2) * v (t - τ) q - gaussProfile m r|
      ≤ |τ ^ ((m : ℝ) / 2) * v (t - τ) q - gaussProfile m ‖y‖| +
          |gaussProfile m ‖y‖ - gaussProfile m r| := abs_sub_le _ _ _
    _ ≤ δ / 2 + δ / 2 := by
        gcongr
        rw [abs_sub_comm]
        exact hGG.le
    _ = δ := by ring

/-- **Headline (universe-polymorphic): pointwise Gaussian asymptotics over the blow-up
children.** -/
theorem chartKernelPointwiseGaussianU_of_blowup_children
    (hG : ChartBlowupDistanceStatement.{u})
    (hK : ChartBlowupGaussianConvergenceStatement.{u}) :
    ChartKernelPointwiseGaussianStatementU.{u} :=
  chartKernelPointwiseGaussian_of_rescaled (chartKernelRescaledGaussian_of_children hG hK)

/-- **Headline: the frozen `ChartKernelPointwiseGaussianStatement` over the blow-up
children.** -/
theorem chartKernelPointwiseGaussian_of_blowup_children
    (hG : ChartBlowupDistanceStatement.{0})
    (hK : ChartBlowupGaussianConvergenceStatement.{0}) :
    ChartKernelPointwiseGaussianStatement :=
  chartKernelPointwiseGaussianStatement_of_U
    (chartKernelPointwiseGaussianU_of_blowup_children hG hK)

end RicciFlow.Bamler.Structure
