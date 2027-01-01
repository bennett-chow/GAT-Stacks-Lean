/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.HessianMean
import CheegerColdingNaber.Geometry.Metric.MixedGradientLimit

/-! Harmonicity supplies the uniform Hessian inputs for mixed-gradient convergence. -/
noncomputable section
open Set Filter Bundle Manifold MeasureTheory Metric WithLp
open scoped Topology ENNReal Manifold ContDiff NNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Connection Tensor0SBundle Geometry.Operator Geometry.Riemannian
open Geometry.Riemannian.Exponential Geometry.Riemannian.VolumeComparison Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual smooth gradients become orthogonal when their values approximate
independent product coordinates, with sharp gradient control and local harmonicity.
Uniform Hessian energies, source covers and path estimates are derived. -/
theorem tendsto_lintegral_cond_inner_gradFun_zero_of_harmonic_product_approximation
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {q ρ R : ℝ}
    (hq : 0 ≤ q) (hρ : 0 < ρ) (hR : 9 * ρ ≤ R)
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (24 * ρ))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace (WithLp 2 (ℝ × Y))] [BorelSpace (WithLp 2 (ℝ × Y))]
    (ν : Measure (WithLp 2 (ℝ × Y))) (η : Measure Y) [SFinite η]
    [Measure.IsOpenPosMeasure η] [IsFiniteMeasureOnCompacts η]
    (hprod : ν.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) = volume.prod η)
    (D : ℝ≥0)
    (hgrowth : ∀ r ∈ Ioo (0 : ℝ) ρ, ∀ y, η (closedBall y (7 * r / 2)) ≤
      (D : ℝ≥0∞) * η (closedBall y (r / 6)))
    (O : WithLp 2 (ℝ × Y)) (F : ∀ i, M i → WithLp 2 (ℝ × Y))
    (hFo : ∀ i, F i (o i) = O)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hdist : ∀ i, ∀ x ∈ riemannianBallOf (g i) (o i) R,
      ∀ y ∈ riemannianBallOf (g i) (o i) R,
      |(riemannianEDistOf (g i) x y).toReal - dist (F i x) (F i y)| ≤ e i)
    (f h : ∀ i, M i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) (24 * ρ)))
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) (24 * ρ)))
    (hfharm : ∀ i, ∀ x ∈ riemannianBallOf (g i) (o i) (24 * ρ),
      laplacian (LeviCivita (g i)) (g i) (f i) x = 0)
    (hhharm : ∀ i, ∀ x ∈ riemannianBallOf (g i) (o i) (24 * ρ),
      laplacian (LeviCivita (g i)) (g i) (h i) x = 0)
    (B : ℝ) (hB : 0 ≤ B)
    (hfg : ∀ i z, z ∈ riemannianBallOf (g i) (o i) (24 * ρ) →
      (g i).inner z (gradFun (g i) (f i) z) (gradFun (g i) (f i) z) ≤ (1 + e i) ^ 2)
    (hhg : ∀ i z, z ∈ riemannianBallOf (g i) (o i) (24 * ρ) →
      Real.sqrt ((g i).inner z (gradFun (g i) (h i) z) (gradFun (g i) (h i) z)) ≤ B)
    (v : Y → ℝ) (C : ℝ≥0) (hv : LipschitzWith C v)
    (hfc : ∀ i z, z ∈ riemannianBallOf (g i) (o i) (3 * ρ) →
      |f i z - (F i z).fst| ≤ e i)
    (hhc : ∀ i z, z ∈ riemannianBallOf (g i) (o i) (3 * ρ) →
      |h i z - v (F i z).snd| ≤ e i) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i, Measurable (F i)) →
    ∀ (μs : ℕ → FiniteMeasure (WithLp 2 (ℝ × Y))) (μ : FiniteMeasure (WithLp 2 (ℝ × Y))),
    Tendsto μs atTop (𝓝 μ) → (μ : Measure _) = ν.restrict (ball O R) →
    ∀ w : ℕ → ℝ≥0∞, (∀ i, w i ≠ 0) → (∀ i, w i ≠ ⊤) →
    (∀ i, (μs i : Measure _) = w i •
      ((riemannianVolumeMeasure I (M i) (g i)).restrict
        (riemannianBallOf (g i) (o i) R)).map (F i)) →
    Tendsto (fun i => ∫⁻ x, ‖(g i).inner x (gradFun (g i) (f i) x)
      (gradFun (g i) (h i) x)‖ₑ
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) ρ]) atTop (𝓝 0) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hF μs μ hconv hrestrict w hw0 hwfin hmap
  obtain ⟨C₀, hC₀, heC₀⟩ := (Metric.isBounded_range_of_tendsto e he).exists_pos_norm_le
  let T := (16 / (8 * ρ) ^ 2 + 8 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
    (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (24 * ρ) /
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (4 * ρ))
  have hT : 0 ≤ T := mul_nonneg (by positivity)
    (div_pos (hyperbolicRadialVolume_pos hq (by positivity))
      (hyperbolicRadialVolume_pos hq (by positivity))).le
  let Hf := Real.sqrt (T * (1 + C₀) ^ 2)
  let Hh := Real.sqrt (T * B ^ 2)
  have hsmall (i : ℕ) : riemannianBallOf (g i) (o i) (5 * ρ) ⊆
      riemannianBallOf (g i) (o i) (24 * ρ) := by
    intro x hx
    exact (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal (5 * ρ) from hx).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hKbig (i : ℕ) : riemannianClosedBallOf (g i) (o i) (8 * ρ) ⊆
      riemannianBallOf (g i) (o i) (24 * ρ) := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by linarith))
  have hthree : 3 * (8 * ρ) = 24 * ρ := by ring
  have hEf (i : ℕ) : (∫ z, normSq0S (g i) z 2 (hessTensorAt (g i) (f i) z)
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianClosedBallOf (g i) (o i) (4 * ρ)])
      ≤ Hf ^ 2 := by
    have hgrad : ∀ x ∈ riemannianClosedBallOf (g i) (o i) (8 * ρ),
        normGradSqFun (g i) (f i) x ≤ (1 + C₀) ^ 2 := by
      intro x hx
      have heabs : |e i| ≤ C₀ := heC₀ (e i) (mem_range_self i)
      have habs : |1 + e i| ≤ 1 + C₀ :=
        (abs_add_le _ _).trans (by simpa using add_le_add_left heabs 1)
      have hsquare : (1 + e i) ^ 2 ≤ (1 + C₀) ^ 2 := by
        nlinarith [abs_nonneg (1 + e i), sq_abs (1 + e i)]
      exact (hfg i x (hKbig i hx)).trans hsquare
    have hh' := integral_cond_closedBall_hessian_le_of_gradient_bound (g i) (hg i) (o i)
      (R := 8 * ρ) (by positivity) hq
      (by simpa only [hthree] using hf i)
      (by simpa only [hthree] using hfharm i)
      (by simpa only [hthree] using hRic i) hgrad
    have hhalf : 8 * ρ / 2 = 4 * ρ := by ring
    rw [hhalf, hthree] at hh'
    simpa only [Hf, Real.sq_sqrt (mul_nonneg hT (sq_nonneg _)), T] using hh'
  have hEh (i : ℕ) : (∫ z, normSq0S (g i) z 2 (hessTensorAt (g i) (h i) z)
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianClosedBallOf (g i) (o i) (4 * ρ)])
      ≤ Hh ^ 2 := by
    have hgrad : ∀ x ∈ riemannianClosedBallOf (g i) (o i) (8 * ρ),
        normGradSqFun (g i) (h i) x ≤ B ^ 2 := by
      intro x hx
      have hs := hhg i x (hKbig i hx)
      have he0 := normGradSqFun_nonneg (g i) (h i) x
      change Real.sqrt (normGradSqFun (g i) (h i) x) ≤ B at hs
      nlinarith [Real.sq_sqrt he0, Real.sqrt_nonneg (normGradSqFun (g i) (h i) x)]
    have hh' := integral_cond_closedBall_hessian_le_of_gradient_bound (g i) (hg i) (o i)
      (R := 8 * ρ) (by positivity) hq
      (by simpa only [hthree] using hh i)
      (by simpa only [hthree] using hhharm i)
      (by simpa only [hthree] using hRic i) hgrad
    have hhalf : 8 * ρ / 2 = 4 * ρ := by ring
    rw [hhalf, hthree] at hh'
    simpa only [Hh, Real.sq_sqrt (mul_nonneg hT (sq_nonneg _)), T] using hh'
  exact tendsto_lintegral_cond_inner_gradFun_zero_of_product_approximation M g hg o hn hq hρ hR
    (fun i x hx v => hRic i x (hsmall i hx) v) ν η hprod D hgrowth O F hFo e he hdist f h
    (fun i => (hf i).mono (hsmall i)) (fun i => (hh i).mono (hsmall i))
    B Hf Hh hB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (fun i x hx => hfg i x (hsmall i hx)) (fun i x hx => hhg i x (hsmall i hx))
    v C hv hfc hhc hF hEf hEh μs μ hconv hrestrict w hw0 hwfin hmap

end DifferentialGeometry
