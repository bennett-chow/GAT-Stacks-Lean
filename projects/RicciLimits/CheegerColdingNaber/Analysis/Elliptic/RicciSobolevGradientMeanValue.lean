/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.RicciBallSobolevMeanValue
import CheegerColdingNaber.Analysis.Elliptic.LocalGradientKato

/-! The actual harmonic-gradient mean-value consequence of an explicit Sobolev inequality. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
  Analysis Analysis.Parabolic.Moser
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The regularization limit gives the actual squared-gradient mean-value
bound for locally harmonic functions. The separate Sobolev hypothesis is retained. -/
theorem normGradSq_le_integral_of_local_ricci_sobolev
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {a b κ S : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 2) (hκ : 0 ≤ κ)
    (hκn : κ ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) (hS : 0 ≤ S)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2) (-κ))
    (hSob : ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ riemannianBallOf g o 2 →
      (∫ x, |ψ x| ^ (2 * parabolicMoserGain (Module.finrank ℝ E))
        ∂riemannianVolumeMeasure I M g) ^ (1 / parabolicMoserGain (Module.finrank ℝ E)) ≤
        S * ((∫ x, normGradSqFun g ψ x ∂riemannianVolumeMeasure I M g) +
          ∫ x, ψ x ^ 2 ∂riemannianVolumeMeasure I M g))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o 2))
    (hharm : ∀ x ∈ riemannianBallOf g o 2, laplacian (LeviCivita g) g u x = 0) :
    ∀ x ∈ riemannianBallOf g o a, normGradSqFun g u x ≤
      ricciMoserMeanValueBound (Module.finrank ℝ E) a b κ S ^ 2 *
        ∫ y in riemannianClosedBallOf g o b, normGradSqFun g u y
          ∂riemannianVolumeMeasure I M g := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let K := riemannianClosedBallOf g o b
  let e := normGradSqFun g u
  let C := ricciMoserMeanValueBound (Module.finrank ℝ E) a b κ S
  let V := μ.real K
  let E₀ := ∫ y in K, e y ∂μ
  have hC : 0 < C := Real.exp_pos _
  have hV : 0 ≤ V := measureReal_nonneg
  have hE0 : 0 ≤ E₀ := integral_nonneg (normGradSqFun_nonneg g u)
  have hK : IsCompact K := hg.closedEBall_isCompact o b
  have hU := isOpen_lt (continuous_riemannianEDist g o) (continuous_const (y := ENNReal.ofReal 2))
  have hKU : K ⊆ riemannianBallOf g o 2 := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 2)).mpr hb)
  have hei : IntegrableOn e K μ :=
    ((contMDiffOn_inner_gradFun g hU hu hu).continuousOn.mono hKU).integrableOn_compact hK
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) := by
    intro x hx v
    exact (mul_le_mul_of_nonneg_right (neg_le_neg hκn)
      (metric_inner_self_nonneg g x v)).trans (hRic x hx v)
  intro x hx
  have hreg (ε : ℝ) (hε : 0 < ε) : e x ≤ C ^ 2 * (ε * V + E₀) := by
    let q := fun y => Real.sqrt (ε + e y)
    have hq := contMDiffOn_regularized_gradient_norm g hU hu hε
    have hpos (y : M) : 0 < q y :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (normGradSqFun_nonneg g u y))
    have hsub (y : M) (hy : y ∈ riemannianBallOf g o 2) :
        -κ * q y ≤ laplacian (LeviCivita g) g q y :=
      laplacian_regularized_gradient_norm_ge_of_contMDiffOn_harmonic
        g hU hu hharm hκ hε hRic hy
    have hbound := le_sqrt_integral_sq_of_local_ricci_sobolev
      g hg hn o ha hab hb hκ hS hRic' hSob hq (fun y _ => hpos y) hsub x hx
    have hmass : (∫ y in K, q y ^ 2 ∂μ) = ε * V + E₀ := by
      have heq (y : M) : q y ^ 2 = ε + e y :=
        Real.sq_sqrt (add_nonneg hε.le (normGradSqFun_nonneg g u y))
      simp_rw [heq]
      rw [integral_add (continuousOn_const.integrableOn_compact hK) hei, integral_const]
      rw [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
      change μ.real K * ε + E₀ = ε * V + E₀
      ring
    change q x ≤ C * (∫ y in K, q y ^ 2 ∂μ) ^ (1 / (2 : ℝ)) at hbound
    rw [hmass, ← Real.sqrt_eq_rpow] at hbound
    have hs := pow_le_pow_left₀ (hpos x).le hbound 2
    change (Real.sqrt (ε + e x)) ^ 2 ≤ (C * Real.sqrt (ε * V + E₀)) ^ 2 at hs
    rw [Real.sq_sqrt (add_nonneg hε.le (normGradSqFun_nonneg g u x)), mul_pow,
      Real.sq_sqrt (add_nonneg (mul_nonneg hε.le hV) hE0)] at hs
    linarith only [hs, hε]
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ / (C ^ 2 * V + 1)
  have hden : 0 < C ^ 2 * V + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have heq : ε * (C ^ 2 * V + 1) = δ := div_mul_cancel₀ δ hden.ne'
  have hh := hreg ε hε
  change e x ≤ C ^ 2 * E₀ + δ
  nlinarith only [hh, heq, hε]
end DifferentialGeometry
