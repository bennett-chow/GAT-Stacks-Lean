/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartKernelPointwiseGaussianBlowup
import RicciFlow.Analysis.Heat.ChartBlowupWidder

/-! # Blow-up convergence to the Gaussian over compactness and Widder

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5317–5325. We prove `ChartBlowupGaussianConvergenceStatement` (from
`ChartKernelPointwiseGaussianBlowup.lean`) over one child,

* `ChartBlowupCompactnessStatement` (step A1): along every sequence `τ_n ↓ 0` a subsequence of
  the rescaled densities `τ_n^{m/2} v_{t-τ_n} ∘ Φ_{τ_n}` converges uniformly on closed balls to
  `w(1, ·)` for a concentrating Euclidean heat limit `w` (forward time, `IsConcentratingHeatLimit`).

Step A2, the identification `w(1, ·) = G(‖·‖)`, is proved
(`IsConcentratingHeatLimit.eq_heatKernel`, `heatKernel_one_eq`, from the repository's Widder-type
uniqueness). The assembly is the sub-subsequence argument: if uniform convergence to `G` failed,
a sequence `τ_n ↓ 0` of bad scales would have a subsequence converging to `G`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf borelSpace_borelOf)
open RicciFlow.Analysis.Heat.BlowUp (densityMeasure)
open RicciFlow.Analysis.Heat.ChartBlowup (IsConcentratingHeatLimit)
open scoped Topology ENNReal NNReal Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **Child (A1): compactness of the rescaled densities with a concentrating heat limit.**
Under the hypotheses of `ChartKernelPointwiseGaussianStatement` (`M : Type u`) and for `L` with
`‖L v‖² = g_t(p)(v, v)`: for every sequence `τ_n > 0`, `τ_n → 0`, there are a subsequence
`τ_{φ n}` and a concentrating Euclidean heat limit `w` (forward time `T = -σ`) such that
`τ_{φ n}^{m/2} v_{t-τ_{φ n}} ∘ Φ_{τ_{φ n}} → w(1, ·)` uniformly on every closed ball.

*Why true.* `u_n(σ, y) = τ_n^{m/2} v(t + τ_n σ, Φ_{τ_n}(y))` solves the conjugate heat equation
of `τ_n⁻¹ Φ_{τ_n}^* g(t + τ_n σ)`, which converges locally smoothly on `(-∞, 0] × ℝ^m` to the
Euclidean metric. The local mean value inequality with mass `≤ 1` gives
`u_n(σ, y) ≤ C_m |σ|^{-m/2}` on compacta for large `n`, interior estimates give local `C^∞`
bounds, and Arzelà–Ascoli with a diagonal argument gives local `C^∞` subconvergence on
`(-∞, 0) × ℝ^m`. The limit `w(T, y) = lim u_n(-T, y)` solves `∂_T w = Δ w`, is nonnegative,
bounded by `C_m T^{-m/2}`, has mass `≤ 1` (Fatou, the rescaled volume density tends to `1`),
and inherits the concentration with `2D` in place of `D` (the rescaled `g_s`-balls of radius
`D√T` lie in Euclidean balls of radius `2D√T` for large `n`). Non-vacuous and consistent: by
the blow-up theorem the limit is always the Gaussian, which has all these properties. -/
def ChartBlowupCompactnessStatement : Prop :=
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
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℝ → EuclideanSpace ℝ (Fin m) → ℝ,
      IsConcentratingHeatLimit m w ∧ ∀ R δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
        ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ R →
          |τs (φ n) ^ ((m : ℝ) / 2) * v (t - τs (φ n)) (blowupChart p L (τs (φ n)) y) -
            w 1 y| ≤ δ

/-- The Gaussian profile is the Euclidean heat kernel at time `1`. -/
theorem gaussProfile_norm_eq_heatKernel_one (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    gaussProfile m ‖y‖ =
      DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel 1 y := by
  rw [RicciFlow.Analysis.Heat.ChartBlowup.heatKernel_one_eq]
  rfl

/-- **Blow-up convergence to the Gaussian over compactness (A1); A2 is proved.** -/
theorem chartBlowupGaussianConvergence_of_compactness
    (hC : ChartBlowupCompactnessStatement.{u}) :
    ChartBlowupGaussianConvergenceStatement.{u} := by
  intro m hm M _ _ _ _ _ g J hJ hRF t ht p v hv hv0 hmass hconc L hL R δ hδ
  by_contra hneg
  push Not at hneg
  have hbad : ∀ n : ℕ, ∃ τ : ℝ, 0 < τ ∧ τ < 1 / ((n : ℝ) + 1) ∧
      ∃ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ R ∧
        δ < |τ ^ ((m : ℝ) / 2) * v (t - τ) (blowupChart p L τ y) - gaussProfile m ‖y‖| :=
    fun n => hneg _ (by positivity)
  choose τs hτs0 hτs1 ys hysR hys using hbad
  have hτs : Tendsto τs atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hτs0 n).le) (fun n => (hτs1 n).le)
  obtain ⟨φ, -, w, hw, hconv⟩ :=
    hC m hm g J hJ hRF t ht p v hv hv0 hmass hconc L hL τs hτs0 hτs
  obtain ⟨n, hn⟩ := (hconv R (δ / 2) (half_pos hδ)).exists
  have h1 := hn (ys (φ n)) (hysR (φ n))
  rw [RicciFlow.Analysis.Heat.ChartBlowup.IsConcentratingHeatLimit.eq_heatKernel hm hw
    one_pos, ← gaussProfile_norm_eq_heatKernel_one] at h1
  have h2 := hys (φ n)
  linarith

/-- **Headline (universe-polymorphic): pointwise Gaussian asymptotics over the geometric
blow-up child and the compactness child.** -/
theorem chartKernelPointwiseGaussianU_of_compactness
    (hG : ChartBlowupDistanceStatement.{u})
    (hC : ChartBlowupCompactnessStatement.{u}) :
    ChartKernelPointwiseGaussianStatementU.{u} :=
  chartKernelPointwiseGaussianU_of_blowup_children hG
    (chartBlowupGaussianConvergence_of_compactness hC)

/-- **Headline: the frozen `ChartKernelPointwiseGaussianStatement` over the geometric blow-up
child and the compactness child.** -/
theorem chartKernelPointwiseGaussian_of_compactness
    (hG : ChartBlowupDistanceStatement.{0})
    (hC : ChartBlowupCompactnessStatement.{0}) :
    ChartKernelPointwiseGaussianStatement :=
  chartKernelPointwiseGaussianStatement_of_U (chartKernelPointwiseGaussianU_of_compactness hG hC)

end RicciFlow.Bamler.Structure
