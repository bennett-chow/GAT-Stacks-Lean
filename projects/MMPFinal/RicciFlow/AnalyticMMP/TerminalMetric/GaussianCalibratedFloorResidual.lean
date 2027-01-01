/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.SourceGaussianLawL2
import RicciFlow.Geometry.Measure.GradientDivergenceLimit
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianFloorResidual

/-!
# Actual calibrated positive-floor residual

The same capacity-calibrated source sequence produces the Gaussian law,
the vanishing profile residual and the gradient weighted-divergence budget.
No separate residual or divergence budget is assumed. The actual uncut
field need not be complete; compact-field survivor assembly is separate.
-/

noncomputable section
open Bundle MeasureTheory Filter WithLp
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual calibrated gradient sources produce the normalized floor-residual budget. -/
theorem eventually_gaussian_floor_residual_le_of_calibration
    (g : ℕ → SmoothRiemannianMetric I M) (m : ℕ → M → ℝ)
    (hm : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (m i)) (hmpos : ∀ i x, 0 < m i x)
    (μ : ℕ → Measure M) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, μ i = (riemannianVolumeMeasure I M (g i)).withDensity
      (fun x => ENNReal.ofReal (m i x)))
    (X Y : ℕ → C^∞⟮I, M; ℝ⟯)
    (B K : ℕ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : ℕ → ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ i j, HasCompactSupport (χ i j : M → ℝ))
    (hχ0 : ∀ i j x, 0 ≤ χ i j x) (hχ1 : ∀ i j x, χ i j x ≤ 1)
    (hlim : ∀ i, ∀ᵐ x ∂μ i, Tendsto (fun j => χ i j x) atTop (𝓝 1))
    (he : ∀ i j, Integrable (fun x =>
      (g i).inner x (gradientFun (g i) (χ i j) x) (gradientFun (g i) (χ i j) x)) (μ i))
    (he0 : ∀ i, Tendsto (fun j => ∫ x,
      (g i).inner x (gradientFun (g i) (χ i j) x) (gradientFun (g i) (χ i j) x) ∂μ i)
      atTop (𝓝 0))
    {A F : ℝ}
    (hBbound : ∀ i x, (g i).inner x (B i x) (B i x) ≤ A ^ 2)
    (hKbound : ∀ i, ∃ C : ℝ, ∀ x, (g i).inner x (K i x) (K i x) ≤ C ^ 2)
    (hX : ∀ i, Integrable (X i : M → ℝ) (μ i))
    (hY : ∀ i, Integrable (Y i : M → ℝ) (μ i))
    (hBX : ∀ i, MemLp (fun x => mvfderiv I (X i) x (B i x) - 1) 2 (μ i))
    (hBY : ∀ i, MemLp (fun x => mvfderiv I (Y i) x (B i x)) 2 (μ i))
    (hBs : ∀ i, MemLp (fun x => weightedDivergence (g i) (m i) (B i) x + X i x / 2) 2 (μ i))
    (hKX : ∀ i, MemLp (fun x => mvfderiv I (X i) x (K i x)) 2 (μ i))
    (hKY : ∀ i, MemLp (fun x => mvfderiv I (Y i) x (K i x) - 1) 2 (μ i))
    (hKs : ∀ i, MemLp (fun x => weightedDivergence (g i) (m i) (K i) x + Y i x / 2) 2 (μ i))
    (hE0 : Tendsto (fun i => (∫ x, (mvfderiv I (X i) x (B i x) - 1) ^ 2 ∂μ i) +
        (∫ x, (mvfderiv I (Y i) x (B i x)) ^ 2 ∂μ i) +
        (∫ x, (weightedDivergence (g i) (m i) (B i) x + X i x / 2) ^ 2 ∂μ i) +
      (∫ x, (mvfderiv I (X i) x (K i x)) ^ 2 ∂μ i) +
        (∫ x, (mvfderiv I (Y i) x (K i x) - 1) ^ 2 ∂μ i) +
        (∫ x, (weightedDivergence (g i) (m i) (K i) x + Y i x / 2) ^ 2 ∂μ i)) atTop (𝓝 0))
    (hBgrad : ∀ i x, B i x = gradientFun (g i) (X i) x)
    (hH : ∀ i, Integrable (fun x => normSq0S (g i) x 2
      (hessianSec (metricCov (g i)) (metricCov_smooth (g i)) (X i) (X i).contMDiff x)) (μ i))
    (hmE : ∀ i, Integrable (fun x => (g i).inner x (gradientFun (g i) (m i) x)
      (gradientFun (g i) (m i) x) / (m i x) ^ 2) (μ i))
    (hmB : ∀ i, (∫ x, (g i).inner x (gradientFun (g i) (m i) x)
      (gradientFun (g i) (m i) x) / (m i x) ^ 2 ∂μ i) ≤ F)
    (hH0 : Tendsto (fun i => ∫ x, normSq0S (g i) x 2
      (hessianSec (metricCov (g i)) (metricCov_smooth (g i)) (X i) (X i).contMDiff x) ∂μ i)
      atTop (𝓝 0))
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ x, 0 ≤ b x)
    (ha1 : (∫ x, a x) = 1) (hb1 : (∫ x, b x) = 1)
    {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    let q := fun i => initiallyNormalizedFloorDensity (μ i)
      (fun s x => gaussianPlaneProfile a b s (X i x, Y i x)) ε
    (∀ i, Integrable
      (fun p : ℝ × M => continuityResidual (g i) (m i) (B i) (q i) p.1 p.2)
      ((volume.restrict (Set.Ioc 0 L)).prod (μ i))) ∧
    ∀ δ > 0, ∀ᶠ i in atTop, (∫ p : ℝ × M,
      |continuityResidual (g i) (m i) (B i) (q i) p.1 p.2|
        ∂(volume.restrict (Set.Ioc 0 L)).prod (μ i)) ≤
        ε * L * Real.sqrt (2 * A ^ 2 * F) / (1 + ε) + δ := by
  have hlaw := tendsto_pair_gaussian_of_total_calibration_energy
    g m hm hmpos μ hμ X Y B K χ hχc hχ0 hχ1 hlim he he0
    (fun i => ⟨A, hBbound i⟩) hKbound hX hY hBX hBY hBs hKX hKY hKs hE0
  have hBG (i : ℕ) : B i = gradG (g i) (X i) := by
    ext x
    rw [grad_g_apply]
    exact hBgrad i x
  have hXbound (i : ℕ) (x : M) :
      (g i).inner x (gradientFun (g i) (X i) x) (gradientFun (g i) (X i) x) ≤ A ^ 2 := by
    rw [← hBgrad i x]
    exact hBbound i x
  have hdiv := eventually_integral_abs_gradient_weightedDivergence_le
    g μ m X hm (fun i x => ne_of_gt (hmpos i x)) hXbound hH hmE hmB hH0
  simp only [← hBG] at hdiv
  have hE3 : Tendsto (fun i =>
      (∫ x, (mvfderiv I (X i) x (B i x) - 1) ^ 2 ∂μ i) +
      (∫ x, (mvfderiv I (Y i) x (B i x)) ^ 2 ∂μ i) +
      (∫ x, (weightedDivergence (g i) (m i) (B i) x + X i x / 2) ^ 2 ∂μ i))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) hE0
    have h₁ : 0 ≤ (∫ x, (mvfderiv I (X i) x (K i x)) ^ 2 ∂μ i) :=
      integral_nonneg fun x => sq_nonneg (mvfderiv I (X i) x (K i x))
    have h₂ : 0 ≤ (∫ x, (mvfderiv I (Y i) x (K i x) - 1) ^ 2 ∂μ i) :=
      integral_nonneg fun x => sq_nonneg (mvfderiv I (Y i) x (K i x) - 1)
    have h₃ : 0 ≤ (∫ x,
        (weightedDivergence (g i) (m i) (K i) x + Y i x / 2) ^ 2 ∂μ i) :=
      integral_nonneg fun x => sq_nonneg (weightedDivergence (g i) (m i) (K i) x + Y i x / 2)
    linarith
  let τ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  have hτ : ∀ᵐ s ∂τ, s ∈ Set.Icc 0 L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ⟨hs.1.le, hs.2⟩
  have hτmass : τ.real Set.univ = L := by
    simp only [τ, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal hL]
  have ht := eventually_gaussian_floor_residual_le
    g m B X Y μ hlaw τ isCompact_Icc hτ ha hb hca hcb hBX hBY hBs hE3
    (fun i => (hdiv.1 i).integrable (by norm_num))
    (Real.sqrt_nonneg _) hε hdiv.2 han hbn ha1 hb1
  simpa only [hτmass] using ht
end AnalyticMMP.TerminalMetric

