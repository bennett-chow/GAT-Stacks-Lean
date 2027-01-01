/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartKernelGaussianUniverse

/-! # The pointwise Gaussian asymptotics from rescaled uniform convergence

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5317–5325. `chartKernelPointwiseGaussian_of_rescaled` proves the universe-polymorphic sibling
`ChartKernelPointwiseGaussianStatementU` of the frozen `ChartKernelPointwiseGaussianStatement`
(step A3 of the blow-up) over one child:

* `ChartKernelRescaledGaussianStatement`: under the same hypotheses, the rescaled density
  `τ^{m/2} v_{t-τ}` is uniformly `δ`-close to the Gaussian profile `G(d_{g_{t-τ}}(p, ·)/√τ)`,
  `G(r) = (4π)^{-m/2} e^{-r²/4}`, on `B_{g_{t-τ}}(p, R√τ)` for small `τ`.

On that ball `d/√τ < R`, so `G(d/√τ) ≥ G(R) > 0`; with `δ = G(R)(1 - e^{-ε})` the rescaled
density lies between `e^{-ε} G` and `e^{ε} G`, and the logarithm of the quotient is exactly the
quantity bounded in the frozen statement.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf borelSpace_borelOf)
open RicciFlow.Analysis.Heat.BlowUp (densityMeasure)
open scoped Topology ENNReal NNReal Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **Child: rescaled uniform convergence to the Gaussian profile.** Under the hypotheses of
`ChartKernelPointwiseGaussianStatement` (`M : Type u`), for all `R` and `δ > 0` and small
`τ > 0`, on `B_{g_{t-τ}}(p, R√τ)`:
`|τ^{m/2} v_{t-τ} - G(d_{g_{t-τ}}(p, ·)/√τ)| ≤ δ`.

*Why true.* Parabolic rescaling by `τ^{-1/2}` about `(p, t)` in a `g_t`-orthonormal chart: the
rescaled densities subconverge locally uniformly (mean value inequality with mass `≤ 1`,
interior estimates) to a nonnegative backward heat solution on `ℝ^m × (-∞, 0)` of mass `≤ 1`
that inherits the concentration, hence has mass `1` and trace `δ_0`, hence is the Gaussian
(Widder). Every subsequential limit being the same, the whole family converges, uniformly on
the rescaled ball `{|y| ≤ R}`, and `d_{g_{t-τ}}(p, ·)/√τ → |y|` uniformly there while `G` is
uniformly continuous. Non-vacuous: flat `ℝ^m` with the backward Gaussian, where the difference
is `0`. -/
def ChartKernelRescaledGaussianStatement : Prop :=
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
    ∀ R δ : ℝ, 0 < δ → ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₁ →
      ∀ q ∈ riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ),
        |τ ^ ((m : ℝ) / 2) * v (t - τ) q -
          gaussProfile m ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ)| ≤ δ

/-! ## Elementary steps -/

theorem gaussProfile_pos (m : ℕ) (r : ℝ) : 0 < gaussProfile m r := by
  unfold gaussProfile; positivity

/-- `G` is decreasing in `r²`. -/
theorem gaussProfile_le_of_sq_le (m : ℕ) {r R : ℝ} (h : r ^ 2 ≤ R ^ 2) :
    gaussProfile m R ≤ gaussProfile m r := by
  unfold gaussProfile
  gcongr

/-- The logarithm of `G`. -/
theorem log_gaussProfile (m : ℕ) (r : ℝ) :
    Real.log (gaussProfile m r) = -(m : ℝ) / 2 * Real.log (4 * Real.pi) - r ^ 2 / 4 := by
  unfold gaussProfile
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_rpow (by positivity),
    Real.log_exp]
  ring

/-- **The log bound from a ratio bound.** If `e^{-ε} G(d/√τ) ≤ τ^{m/2} w ≤ e^{ε} G(d/√τ)` then
`w > 0` and `|-log w - (m/2) log(4πτ) - d²/(4τ)| ≤ ε`. -/
theorem abs_log_le_of_ratio {m : ℕ} {τ w d ε : ℝ} (hτ : 0 < τ)
    (hlo : Real.exp (-ε) * gaussProfile m (d / Real.sqrt τ) ≤ τ ^ ((m : ℝ) / 2) * w)
    (hhi : τ ^ ((m : ℝ) / 2) * w ≤ Real.exp ε * gaussProfile m (d / Real.sqrt τ)) :
    0 < w ∧ |-Real.log w - (m : ℝ) / 2 * Real.log (4 * Real.pi * τ) - d ^ 2 / (4 * τ)| ≤ ε := by
  set G := gaussProfile m (d / Real.sqrt τ) with hG
  have hG0 : 0 < G := gaussProfile_pos _ _
  have hτm : 0 < τ ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos hτ _
  have hW : 0 < τ ^ ((m : ℝ) / 2) * w := lt_of_lt_of_le (by positivity) hlo
  have hw : 0 < w := pos_of_mul_pos_right hW hτm.le
  refine ⟨hw, ?_⟩
  have hlogW : Real.log (τ ^ ((m : ℝ) / 2) * w) =
      (m : ℝ) / 2 * Real.log τ + Real.log w := by
    rw [Real.log_mul hτm.ne' hw.ne', Real.log_rpow hτ]
  have hlogG : Real.log G = -(m : ℝ) / 2 * Real.log (4 * Real.pi) - d ^ 2 / (4 * τ) := by
    rw [hG, log_gaussProfile, div_pow, Real.sq_sqrt hτ.le]
    ring
  have hid : -Real.log w - (m : ℝ) / 2 * Real.log (4 * Real.pi * τ) - d ^ 2 / (4 * τ) =
      Real.log G - Real.log (τ ^ ((m : ℝ) / 2) * w) := by
    rw [hlogW, hlogG, Real.log_mul (by positivity) hτ.ne']
    ring
  rw [hid]
  have h1 : Real.log (Real.exp (-ε) * G) ≤ Real.log (τ ^ ((m : ℝ) / 2) * w) :=
    Real.log_le_log (by positivity) hlo
  have h2 : Real.log (τ ^ ((m : ℝ) / 2) * w) ≤ Real.log (Real.exp ε * G) :=
    Real.log_le_log hW hhi
  rw [Real.log_mul (Real.exp_pos _).ne' hG0.ne', Real.log_exp] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- An absolute bound `|W - G| ≤ G (1 - e^{-ε})` gives `e^{-ε} G ≤ W ≤ e^{ε} G`. -/
theorem ratio_of_abs_sub_le {W G ε : ℝ} (hG : 0 ≤ G) (h : |W - G| ≤ G * (1 - Real.exp (-ε))) :
    Real.exp (-ε) * G ≤ W ∧ W ≤ Real.exp ε * G := by
  have h' := abs_le.mp h
  have hsum : 2 ≤ Real.exp ε + Real.exp (-ε) := by
    have h1 := Real.add_one_le_exp ε
    have h2 := Real.add_one_le_exp (-ε)
    linarith
  constructor
  · nlinarith [h'.1]
  · nlinarith [h'.2]

/-! ## The assembly (A3) -/

/-- **Pointwise Gaussian asymptotics over rescaled uniform convergence.** -/
theorem chartKernelPointwiseGaussian_of_rescaled
    (hA : ChartKernelRescaledGaussianStatement.{u}) :
    ChartKernelPointwiseGaussianStatementU.{u} := by
  intro m hm M _ _ _ _ _ g J hJ hRF t ht p v hv hv0 hmass hconc R ε hε
  set g0 := gaussProfile m R with hg0
  have hg00 : 0 < g0 := gaussProfile_pos _ _
  have he : 0 < 1 - Real.exp (-ε) := by
    have : Real.exp (-ε) < 1 := by
      simpa using Real.exp_lt_exp.mpr (show -ε < 0 by linarith)
    linarith
  obtain ⟨τ₁, hτ₁, hA'⟩ :=
    hA m hm g J hJ hRF t ht p v hv hv0 hmass hconc R (g0 * (1 - Real.exp (-ε)))
      (mul_pos hg00 he)
  refine ⟨τ₁, hτ₁, fun τ hτ hτ₁' q hq => ?_⟩
  have hclose := hA' τ hτ hτ₁' q hq
  set d := (riemannianEDistOf (g (t - τ)) p q).toReal with hd
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hdR : d < R * Real.sqrt τ := ENNReal.toReal_lt_of_lt_ofReal hq
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hr0 : 0 ≤ d / Real.sqrt τ := div_nonneg hd0 hsq.le
  have hrR : d / Real.sqrt τ < R := (div_lt_iff₀ hsq).mpr hdR
  have hGle : g0 ≤ gaussProfile m (d / Real.sqrt τ) :=
    gaussProfile_le_of_sq_le m (pow_le_pow_left₀ hr0 hrR.le 2)
  have hclose' : |τ ^ ((m : ℝ) / 2) * v (t - τ) q - gaussProfile m (d / Real.sqrt τ)| ≤
      gaussProfile m (d / Real.sqrt τ) * (1 - Real.exp (-ε)) :=
    hclose.trans (mul_le_mul_of_nonneg_right hGle he.le)
  obtain ⟨hlo, hhi⟩ := ratio_of_abs_sub_le (gaussProfile_nonneg _ _) hclose'
  exact abs_log_le_of_ratio hτ hlo hhi

/-- **The frozen Type-0 statement over the rescaled child.** -/
theorem chartKernelPointwiseGaussian_of_rescaledChild
    (hA : ChartKernelRescaledGaussianStatement.{0}) :
    ChartKernelPointwiseGaussianStatement :=
  chartKernelPointwiseGaussianStatement_of_U (chartKernelPointwiseGaussian_of_rescaled hA)

end RicciFlow.Bamler.Structure
