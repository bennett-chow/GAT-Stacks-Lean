/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianUniformTensorTransfer
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianActionLimit

/-!
# Terminal action from actual source energies

On a fixed smooth source manifold with varying weighted metrics, the
actual tensor relation, uniform energy bounds, vanishing calibration,
Hessian and acceleration energies, and actual Gaussian coordinate laws
give the sharp terminal action bound. The fiber error, its parameter
integrability and its vanishing are produced inside the proof. All
profile scales are fixed before the source limit.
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
/-- Actual source energies and Gaussian laws give the sharp eventual terminal-action bound. -/
theorem eventually_gaussian_terminal_action_le_of_source_energies
    {J : Type*} {l : Filter J}
    (g : J → SmoothRiemannianMetric I M) (m : J → M → ℝ)
    (μ : J → Measure M) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, μ i = (riemannianVolumeMeasure I M (g i)).withDensity
      (fun x => ENNReal.ofReal (m i x)))
    (X Y : J → C^∞⟮I, M; ℝ⟯)
    (B K : J → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : J → ℕ → C^∞⟮I, M; ℝ⟯) (φ : J → C^∞⟮I, M; ℝ⟯)
    (S : J → (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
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
      (hessianSec (metricCov (g i)) (metricCov_smooth (g i)) (X i) (X i).contMDiff x) ∂μ i) l (𝓝 0))
    (hE0 : Tendsto (fun i => (∫ x, (mvfderiv I (X i) x (B i x) - 1) ^ 2 ∂μ i) +
        (∫ x, (mvfderiv I (Y i) x (B i x)) ^ 2 ∂μ i) +
        (∫ x, (weightedDivergence (g i) (m i) (B i) x + X i x / 2) ^ 2 ∂μ i) +
      (∫ x, (mvfderiv I (X i) x (K i x)) ^ 2 ∂μ i) +
        (∫ x, (mvfderiv I (Y i) x (K i x) - 1) ^ 2 ∂μ i) +
        (∫ x, (weightedDivergence (g i) (m i) (K i) x + Y i x / 2) ^ 2 ∂μ i)) l (𝓝 0))
    (hc0 : Tendsto (fun i => (∫ x, (g i).inner x ((LeviCivita (g i)).toFun (B i) x (B i x))
      ((LeviCivita (g i)).toFun (B i) x (B i x)) ∂μ i) +
      (∫ x, (g i).inner x ((LeviCivita (g i)).toFun (K i) x (K i x))
      ((LeviCivita (g i)).toFun (K i) x (K i x)) ∂μ i)) l (𝓝 0))
    (hlaw : Tendsto (β := ProbabilityMeasure (ℝ × ℝ))
      (fun i => (⟨(μ i).map (fun x => (X i x, Y i x)), inferInstance⟩ :
        ProbabilityMeasure (ℝ × ℝ))) l
      (𝓝 (⟨volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z)),
        isProbabilityMeasure_gaussianPlaneDensity⟩ : ProbabilityMeasure (ℝ × ℝ))))
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ x, 0 ≤ b x)
    (ha1 : (∫ x, a x) = 1) (hb1 : (∫ x, b x) = 1)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R) :
    ∀ ε > 0, ∀ᶠ i in l,
      (∫ s in (0 : ℝ)..L, ∫ x,
        gaussianPlaneProfile a (rescaledDensity b R) s (X i x, Y i x) *
          S i x (B i x) (B i x) ∂μ i) ≤
        L + W * (∫ x, |deriv a x|) +
          W * L / (2 * R ^ 2) * (∫ y, |deriv (deriv b) y|) + ε := by
  let bR := rescaledDensity b R
  have hbR := contDiff_rescaledDensity hb R
  have hcbR := hasCompactSupport_rescaledDensity hcb hR
  obtain ⟨C₀, hC₀, hcoef⟩ := exists_uniform_bound_gaussianPlaneProfile_firstDerivatives
    ha hbR hca hcbR (isCompact_Icc : IsCompact (Set.Icc 0 L))
  obtain ⟨C₁, hC₁, hcomp⟩ := exists_uniform_bound_gaussianComparisonCoefficients
    ha hbR hca hcbR (isCompact_Icc : IsCompact (Set.Icc 0 L))
  let Henergy : J → ℝ := fun i => ∫ x, normSq0S (g i) x 2
      (hessianSec (metricCov (g i)) (metricCov_smooth (g i)) (X i) (X i).contMDiff x) ∂μ i
  let Eenergy : J → ℝ := fun i => (∫ x, (mvfderiv I (X i) x (B i x) - 1) ^ 2 ∂μ i) +
        (∫ x, (mvfderiv I (Y i) x (B i x)) ^ 2 ∂μ i) +
        (∫ x, (weightedDivergence (g i) (m i) (B i) x + X i x / 2) ^ 2 ∂μ i) +
      (∫ x, (mvfderiv I (X i) x (K i x)) ^ 2 ∂μ i) +
        (∫ x, (mvfderiv I (Y i) x (K i x) - 1) ^ 2 ∂μ i) +
        (∫ x, (weightedDivergence (g i) (m i) (K i) x + Y i x / 2) ^ 2 ∂μ i)
  let Cenergy : J → ℝ := fun i => (∫ x, (g i).inner x ((LeviCivita (g i)).toFun (B i) x (B i x))
      ((LeviCivita (g i)).toFun (B i) x (B i x)) ∂μ i) +
      (∫ x, (g i).inner x ((LeviCivita (g i)).toFun (K i) x (K i x))
      ((LeviCivita (g i)).toFun (K i) x (K i x)) ∂μ i)
  let η : J → ℝ := fun i => gaussianTransferError
    (Module.finrank ℝ E : ℝ) C₀ C₁ A W P (2 * C₀ ^ 2 * N) F
    (Henergy i) (Eenergy i) (Cenergy i)
  have hη : Tendsto η l (𝓝 0) := tendsto_gaussianTransferError_zero
    (Module.finrank ℝ E : ℝ) C₀ C₁ A W P (2 * C₀ ^ 2 * N) F hH0 hE0 hc0
  have hf (i : J) : Integrable (fun x => S i x (B i x) (B i x)) (μ i) := by
    have hi := (integrable_weighted_positive_bilinear_of_trace (g i) (μ i) (S i)
      (hS i) (B i) (fun _ => (1 : ℝ)) (hSB i) aestronglyMeasurable_const
      (fun _ => by norm_num : ∀ x : M, |(1 : ℝ)| ≤ 1) (hB i) (htr i)).1
    simpa only [one_mul] using hi
  have herr (i : J) (s : ℝ) (hs : s ∈ Set.Icc 0 L) :
      |(∫ x, gaussianPlaneProfile a bR s (X i x, Y i x) *
          S i x (B i x) (B i x) ∂μ i) -
        (∫ x, gaussianPlaneProfile a bR s (X i x, Y i x) ∂μ i) +
        (∫ x, φ i x * ((1 / 2 : ℝ) *
          planeSecondSum (gaussianPlaneProfile a bR s) (X i x, Y i x)) ∂μ i)| ≤ η i := by
    let ν : Measure M := (riemannianVolumeMeasure I M (g i)).withDensity
      (fun x => ENNReal.ofReal (m i x))
    have hν : μ i = ν := hμ i
    let : IsProbabilityMeasure ν := hν ▸ inferInstance
    have ht := abs_gaussian_positive_tensor_transfer_le_uniform_energy (g i) (hm i) (hmpos i)
      (χ i) (hχc i) (hχ0 i) (hχ1 i) ((hμ i) ▸ hlim i) ((hμ i) ▸ he i) ((hμ i) ▸ he0 i)
      ha hbR hca hcbR (X i).contMDiff (Y i).contMDiff (B i) (K i) s (φ i)
      hC₀ hC₁ hW (hφW i) ((hμ i) ▸ hφ i)
      (fun x => ⟨(hcoef s hs (X i x, Y i x)).2.1,
        (hcoef s hs (X i x, Y i x)).2.2.1, (hcoef s hs (X i x, Y i x)).1⟩)
      (fun x => (hcomp s hs (X i x, Y i x)).1)
      (fun x => (hcomp s hs (X i x, Y i x)).2)
      (hB i) (hK i) ((hμ i) ▸ hBX i) ((hμ i) ▸ hBY i) ((hμ i) ▸ hBs i)
      ((hμ i) ▸ hKX i) ((hμ i) ▸ hKY i) ((hμ i) ▸ hKs i) ((hμ i) ▸ hcB i) ((hμ i) ▸ hcK i)
      (hBgrad i) (S i) (hS i) ((hμ i) ▸ hSB i) (hidentity i) ((hμ i) ▸ htr i)
      ((hμ i) ▸ hH i) ((hμ i) ▸ hRic i) ((hμ i) ▸ hXe i) ((hμ i) ▸ hYe i) ((hμ i) ▸ hmE i)
      ((hμ i) ▸ hφE i) ((hμ i) ▸ hXY i) ((hμ i) ▸ hmB i)
    simpa only [η, Henergy, Eenergy, Cenergy, ← hμ i] using ht.2
  apply eventually_gaussian_action_le_of_pair_law
    (fun i => (X i).contMDiff.continuous.measurable.prodMk
      (Y i).contMDiff.continuous.measurable) hlaw
    ha hb hca hcb han hbn ha1 hb1 hL hR hW hf
    (fun i => (φ i).contMDiff.continuous.measurable.aestronglyMeasurable) hφW
    (e := fun i _ => η i) (fun i => integrable_const (η i))
  · simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_zero] using
      hη.const_mul L
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact herr i s ⟨hs.1.le, hs.2⟩
end AnalyticMMP.TerminalMetric
