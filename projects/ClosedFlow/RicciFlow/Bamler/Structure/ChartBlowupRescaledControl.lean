/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartBlowupCompactness
import RicciFlow.Bamler.Structure.ChartKernelPointwiseGaussianMain

/-! # Chart control of the rescaled densities: the four conjuncts

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5317–5325, step A1. The frozen `ChartBlowupRescaledControlStatement` (from
`ChartBlowupCompactness.lean`) is the conjunction of four statements about the rescaled
densities `u_n = blowupRescaled p L v t τs n`, each under the same hypotheses:

* `ChartBlowupRescaledJetStatement` (J): eventual smoothness and eventually bounded mixed jets
  on the cylinders `[a, b] × B(0, R)`, `a > 0`;
* `ChartBlowupRescaledEquationStatement` (E): `∂_T u_n - Δ u_n → 0` pointwise;
* `ChartBlowupRescaledMassStatement` (M): eventual ball masses `≤ 1 + δ`;
* `ChartBlowupRescaledConcentrationStatement` (C): parabolic concentration at `0`.

Here we prove the conjunction from the four (`chartBlowupRescaledControl_of_children`) and
compose the chain to the universe-polymorphic pointwise Gaussian statement
(`chartKernelPointwiseGaussianU_of_rescaledChildren`). The mass and concentration statements
are proved in `ChartBlowupRescaledControlMass.lean`.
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

/-- **Child (J): smoothness and mixed jets of the rescaled densities.** Under the hypotheses
of `ChartBlowupRescaledControlStatement`, `u_n` is eventually smooth on each cylinder
`[a, b] × B(0, R)`, `a > 0`, with eventually bounded mixed jets `∂_y^j ∂_T^k`.

*Why true.* `u_n` solves `∂_T u = Δ_{G_n} u + c_n u` with `G_n → δ`, `c_n → 0` locally
smoothly (smoothness of `g` near `(p, t)`); ball masses are bounded (child (M)); the proved
`euclideanParabolicInterior` gives uniform jet bounds. -/
def ChartBlowupRescaledJetStatement : Prop :=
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
      (∀ a b R : ℝ, 0 < a → a < b → ∀ᶠ n in atTop,
        ContDiffOn ℝ ∞ (Function.uncurry (blowupRescaled p L v t τs n)) (Icc a b ×ˢ ball 0 R)) ∧
      (∀ a b R : ℝ, 0 < a → a < b → ∀ k j : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ T ∈ Icc a b, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
          ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin k
            (fun s => blowupRescaled p L v t τs n s y) (Icc a b) T) x‖ ≤ C)

/-- **Child (E): the approximate Euclidean heat equation.** `∂_T u_n - Δ u_n → 0` pointwise.

*Why true.* `∂_T u_n - Δ u_n = (Δ_{G_n} - Δ) u_n + c_n u_n`; the `2`-jet of `u_n` at the point
is bounded (child (J)), while `G_n → δ` in `C¹` and `c_n → 0` at the point. -/
def ChartBlowupRescaledEquationStatement : Prop :=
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
      (∀ T : ℝ, 0 < T → ∀ x, Tendsto
        (fun n => deriv (fun s => blowupRescaled p L v t τs n s x) T -
          Laplacian.laplacian (blowupRescaled p L v t τs n T) x) atTop (𝓝 0))

/-- **Child (M): eventual ball masses.** `∫_{B̄(0, R)} u_n(T) ≤ 1 + δ` eventually.

*Why true.* The ball integral is the `v`-mass of its chart image weighted by the inverse of
the rescaled volume density, which tends to `1` uniformly on the ball. -/
def ChartBlowupRescaledMassStatement : Prop :=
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
      (∀ T : ℝ, 0 < T → ∀ R δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
        ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
          ENNReal.ofReal (blowupRescaled p L v t τs n T x) ≤ ENNReal.ofReal (1 + δ))

/-- **Child (C): parabolic concentration.** For each `ε` there is `D` with
`∫_{B̄(0, D√T)} u_n(T) ≥ 1 - ε` eventually, for each `T > 0`.

*Why true.* The `g_s`-ball of radius `D₀√(τ_n T)` about `p` lies in the chart image of
`B̄(0, (D₀ + 1)√T)` (`chartBlowupDistance`), and the volume density ratio tends to `1`. -/
def ChartBlowupRescaledConcentrationStatement : Prop :=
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
      (∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
        1 - ENNReal.ofReal ε ≤ ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m))
          (D * Real.sqrt T), ENNReal.ofReal (blowupRescaled p L v t τs n T x))

/-- **The chart control of the rescaled densities over its four conjuncts.** -/
theorem chartBlowupRescaledControl_of_children
    (hJ : ChartBlowupRescaledJetStatement.{u}) (hE : ChartBlowupRescaledEquationStatement.{u})
    (hM : ChartBlowupRescaledMassStatement.{u})
    (hC : ChartBlowupRescaledConcentrationStatement.{u}) :
    ChartBlowupRescaledControlStatement.{u} := by
  intro m hm M _ _ _ _ _ g J hJc hRF t ht p v hv hv0 hmass hconc L hL τs hτs0 hτs
  obtain ⟨h1, h2⟩ := hJ m hm g J hJc hRF t ht p v hv hv0 hmass hconc L hL τs hτs0 hτs
  exact ⟨h1, h2, hE m hm g J hJc hRF t ht p v hv hv0 hmass hconc L hL τs hτs0 hτs,
    hM m hm g J hJc hRF t ht p v hv hv0 hmass hconc L hL τs hτs0 hτs,
    hC m hm g J hJc hRF t ht p v hv hv0 hmass hconc L hL τs hτs0 hτs⟩

/-- **The pointwise Gaussian asymptotics (universe-polymorphic) over the four conjuncts.** -/
theorem chartKernelPointwiseGaussianU_of_rescaledChildren
    (hJ : ChartBlowupRescaledJetStatement.{u}) (hE : ChartBlowupRescaledEquationStatement.{u})
    (hM : ChartBlowupRescaledMassStatement.{u})
    (hC : ChartBlowupRescaledConcentrationStatement.{u}) :
    ChartKernelPointwiseGaussianStatementU.{u} :=
  chartKernelPointwiseGaussianU_of_children
    (chartBlowupCompactness_of_rescaledControl
      (chartBlowupRescaledControl_of_children hJ hE hM hC))

end RicciFlow.Bamler.Structure
