/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianTensorAction
import RicciFlow.AnalyticMMP.TerminalMetric.SourceGaussianLawL2
import RicciFlow.AnalyticMMP.TerminalMetric.BackgroundTensorLimit
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianFloorLimit

/-!
# Positive-floor terminal action from actual calibrated sources

The same actual calibration sequence produces the Gaussian law, profile
budget, background budget and initial normalization. The positive-floor
action has its sharp explicit bound with no separate action or law input.
All geometric source hypotheses remain explicit; a canonical singular-flow
producer is not asserted by this theorem.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure GaussianCalculus
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- The actual calibrated tensor sources give the sharp positive-floor action bound. -/
theorem eventually_gaussian_floor_terminal_action_le_of_calibration
    (g : ℕ → SmoothRiemannianMetric I M) (m : ℕ → M → ℝ)
    (μ : ℕ → Measure M) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, μ i = (riemannianVolumeMeasure I M (g i)).withDensity
      (fun x => ENNReal.ofReal (m i x)))
    (X Y : ℕ → C^∞⟮I, M; ℝ⟯)
    (B K : ℕ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : ℕ → ℕ → C^∞⟮I, M; ℝ⟯) (φ : ℕ → C^∞⟮I, M; ℝ⟯)
    (S : ℕ → (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    {A W P N F : ℝ} (hW : 0 ≤ W)
    (hm : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (m i))
    (hmpos : ∀ i x, 0 < m i x)
    (hχc : ∀ i j, HasCompactSupport (χ i j : M → ℝ))
    (hχ0 : ∀ i j x, 0 ≤ χ i j x)
    (hχ1 : ∀ i j x, χ i j x ≤ 1)
    (hlim : ∀ i, ∀ᵐ x ∂μ i, Tendsto (fun j => χ i j x) atTop (𝓝 1))
    (he : ∀ i j, Integrable
      (fun x => (g i).inner x (gradientFun (g i) (χ i j) x) (gradientFun (g i) (χ i j) x)) (μ i))
    (he0 : ∀ i, Tendsto (fun j => ∫ x,
      (g i).inner x (gradientFun (g i) (χ i j) x) (gradientFun (g i) (χ i j) x) ∂μ i) atTop (𝓝 0))
    (hφW : ∀ i x, |φ i x| ≤ W)
    (hφ : ∀ i, Integrable (fun x =>
      (g i).inner x (gradientFun (g i) (φ i) x) (gradientFun (g i) (φ i) x)) (μ i))
    (hB : ∀ i x, (g i).inner x (B i x) (B i x) ≤ A ^ 2)
    (hK : ∀ i x, (g i).inner x (K i x) (K i x) ≤ A ^ 2)
    (hBX : ∀ i, MemLp (fun x => mvfderiv I (X i) x (B i x) - 1) 2 (μ i))
    (hBY : ∀ i, MemLp (fun x => mvfderiv I (Y i) x (B i x)) 2 (μ i))
    (hBs : ∀ i, MemLp (fun x => weightedDivergence (g i) (m i) (B i) x + X i x / 2) 2 (μ i))
    (hKX : ∀ i, MemLp (fun x => mvfderiv I (X i) x (K i x)) 2 (μ i))
    (hKY : ∀ i, MemLp (fun x => mvfderiv I (Y i) x (K i x) - 1) 2 (μ i))
    (hKs : ∀ i, MemLp (fun x => weightedDivergence (g i) (m i) (K i) x + Y i x / 2) 2 (μ i))
    (hcB : ∀ i, Integrable (fun x => (g i).inner x ((LeviCivita (g i)).toFun (B i) x (B i x))
      ((LeviCivita (g i)).toFun (B i) x (B i x))) (μ i))
    (hcK : ∀ i, Integrable (fun x => (g i).inner x ((LeviCivita (g i)).toFun (K i) x (K i x))
      ((LeviCivita (g i)).toFun (K i) x (K i x))) (μ i))
    (hKd : ∀ i x, divergence (LeviCivita (g i)) (K i) x = 0)
    (hBgrad : ∀ i x, B i x = gradientFun (g i) (X i) x)
    (hS : ∀ i x, (S i x).IsPosSemidef)
    (hSB : ∀ i, AEStronglyMeasurable (fun x => S i x (B i x) (B i x)) (μ i))
    (hidentity : ∀ i x, S i x (B i x) (B i x) =
      (g i).inner x (B i x) (B i x) - 2 * metricRicciAt (g i) x (fun _ : Fin 2 => B i x) -
        (hessFun (g i) (φ i) x (B i x) (B i x) + hessFun (g i) (φ i) x (K i x) (K i x)) / 2)
    (htr : ∀ i, Integrable (fun x => LinearMap.trace ℝ (TangentSpace I x)
      ((tangentMetricData (g i) x).metric.sharp.toLinearMap.comp (S i x))) (μ i))
    (hH : ∀ i, Integrable (fun x => normSq0S (g i) x 2
      (hessianSec (metricCov (g i)) (metricCov_smooth (g i)) (X i) (X i).contMDiff x)) (μ i))
    (hRic : ∀ i, Integrable (fun x => metricRicciAt (g i) x (fun _ : Fin 2 => B i x)) (μ i))
    (hXe : ∀ i, Integrable (fun x =>
      (g i).inner x (gradientFun (g i) (X i) x) (gradientFun (g i) (X i) x)) (μ i))
    (hYe : ∀ i, Integrable (fun x =>
      (g i).inner x (gradientFun (g i) (Y i) x) (gradientFun (g i) (Y i) x)) (μ i))
    (hmE : ∀ i, Integrable (fun x =>
      (g i).inner x (gradientFun (g i) (m i) x) (gradientFun (g i) (m i) x) /
      (m i x) ^ 2) (μ i))
    (hφE : ∀ i, (∫ x,
      (g i).inner x (gradientFun (g i) (φ i) x) (gradientFun (g i) (φ i) x) ∂μ i) ≤ P)
    (hXY : ∀ i, (∫ x, (g i).inner x (gradientFun (g i) (X i) x) (gradientFun (g i) (X i) x) ∂μ i) +
      (∫ x, (g i).inner x (gradientFun (g i) (Y i) x) (gradientFun (g i) (Y i) x) ∂μ i) ≤ N)
    (hmB : ∀ i, (∫ x,
      (g i).inner x (gradientFun (g i) (m i) x) (gradientFun (g i) (m i) x) / (m i x) ^ 2 ∂μ i) ≤ F)
    (hH0 : Tendsto (fun i => ∫ x, normSq0S (g i) x 2
      (hessianSec (metricCov (g i)) (metricCov_smooth (g i)) (X i) (X i).contMDiff x) ∂μ i)
      atTop (𝓝 0))
    (hE0 : Tendsto (fun i => (∫ x, (mvfderiv I (X i) x (B i x) - 1) ^ 2 ∂μ i) +
        (∫ x, (mvfderiv I (Y i) x (B i x)) ^ 2 ∂μ i) +
        (∫ x, (weightedDivergence (g i) (m i) (B i) x + X i x / 2) ^ 2 ∂μ i) +
      (∫ x, (mvfderiv I (X i) x (K i x)) ^ 2 ∂μ i) +
        (∫ x, (mvfderiv I (Y i) x (K i x) - 1) ^ 2 ∂μ i) +
        (∫ x, (weightedDivergence (g i) (m i) (K i) x + Y i x / 2) ^ 2 ∂μ i)) atTop (𝓝 0))
    (hc0 : Tendsto (fun i => (∫ x, (g i).inner x ((LeviCivita (g i)).toFun (B i) x (B i x))
      ((LeviCivita (g i)).toFun (B i) x (B i x)) ∂μ i) +
      (∫ x, (g i).inner x ((LeviCivita (g i)).toFun (K i) x (K i x))
      ((LeviCivita (g i)).toFun (K i) x (K i x)) ∂μ i)) atTop (𝓝 0))
    (hXint : ∀ i, Integrable (X i : M → ℝ) (μ i))
    (hYint : ∀ i, Integrable (Y i : M → ℝ) (μ i))
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ x, 0 ≤ b x)
    (ha1 : (∫ x, a x) = 1) (hb1 : (∫ x, b x) = 1)
    {ε L R : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (hR : 0 < R) :
    let q := fun i => initiallyNormalizedFloorDensity (μ i)
      (fun s x => gaussianPlaneProfile a (rescaledDensity b R) s (X i x, Y i x)) ε
    ∀ δ > 0, ∀ᶠ i in atTop,
      (∫ s in (0 : ℝ)..L, ∫ x, q i s x * S i x (B i x) (B i x) ∂μ i) ≤
        (L + W * (∫ x, |deriv a x|) +
          W * L / (2 * R ^ 2) * (∫ y, |deriv (deriv b) y|) +
          ε * L * (A ^ 2 + Real.sqrt P * Real.sqrt (6 * A ^ 4 * F))) / (1 + ε) + δ := by
  have hlaw := tendsto_pair_gaussian_of_total_calibration_energy
    g m hm hmpos μ hμ X Y B K χ hχc hχ0 hχ1 hlim he he0
    (fun i => ⟨A, hB i⟩) (fun i => ⟨A, hK i⟩) hXint hYint
    hBX hBY hBs hKX hKY hKs hE0
  have hprofile := eventually_gaussian_terminal_action_le_of_source_energies
    g m μ hμ X Y B K χ φ S hW hm hmpos hχc hχ0 hχ1 hlim he he0
    hφW hφ hB hK hBX hBY hBs hKX hKY hKs hcB hcK hBgrad hS hSB hidentity
    htr hH hRic hXe hYe hmE hφE hXY hmB hH0 hE0 hc0 hlaw
    ha hb hca hcb han hbn ha1 hb1 hL hR
  have hBG (i : ℕ) : B i = gradG (g i) (X i) := by
    ext x
    rw [grad_g_apply]
    exact hBgrad i x
  have hXbound (i : ℕ) (x : M) :
      (g i).inner x (gradientFun (g i) (X i) x) (gradientFun (g i) (X i) x) ≤ A ^ 2 := by
    rw [← hBgrad i x]
    exact hB i x
  have hback := eventually_background_positive_tensor_le
    g m μ hμ X φ K χ S hm hmpos hXbound hK hKd hχc hχ0 hχ1 hlim he he0 hS
    (by simpa only [← hBG] using hSB)
    (by simpa only [← hBG] using hidentity)
    htr (by simpa only [← hBG] using hRic) hH hmE hφ
    (by simpa only [← hBG] using hcB) hcK hφE hmB hH0
    (by simpa only [← hBG] using hc0)
  simp only [← hBG] at hback
  have hf (i : ℕ) : Integrable (fun x => S i x (B i x) (B i x)) (μ i) := by
    have hi := (integrable_weighted_positive_bilinear_of_trace (g i) (μ i) (S i)
      (hS i) (B i) (fun _ => (1 : ℝ)) (hSB i) aestronglyMeasurable_const
      (fun _ => by norm_num : ∀ x : M, |(1 : ℝ)| ≤ 1) (hB i) (htr i)).1
    simpa only [one_mul] using hi
  have hbase : 0 ≤ L + W * (∫ x, |deriv a x|) +
      W * L / (2 * R ^ 2) * (∫ y, |deriv (deriv b) y|) :=
    add_nonneg (add_nonneg hL (mul_nonneg hW (integral_nonneg fun _ => abs_nonneg _)))
      (mul_nonneg (div_nonneg (mul_nonneg hW hL) (mul_nonneg (by norm_num) (sq_nonneg R)))
        (integral_nonneg fun _ => abs_nonneg _))
  have hback0 : 0 ≤ A ^ 2 + Real.sqrt P * Real.sqrt (6 * A ^ 4 * F) :=
    add_nonneg (sq_nonneg A) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact eventually_gaussian_floor_action_le
    (fun i => (X i).contMDiff.continuous.measurable.prodMk
      (Y i).contMDiff.continuous.measurable) hlaw
    ha (contDiff_rescaledDensity hb R) hca (hasCompactSupport_rescaledDensity hcb hR)
    han (rescaledDensity_nonneg hbn hR.le) ha1 (by rw [integral_rescaledDensity b hR, hb1])
    hf hε hL hbase hback0 hprofile hback
end AnalyticMMP.TerminalMetric

