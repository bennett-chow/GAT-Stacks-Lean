/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianCorrectionBudget
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianComparisonBudget
import RicciFlow.Geometry.Measure.CapacityGreenL2

/-!
# Quantitative second potential integration on the actual source

Actual Gaussian fields, calibration errors and acceleration energies
supply every comparison-field and pairing domain in the capacity Green
estimate. The resulting bound retains both the square-root energy error
and the bounded-potential L1 error. No singular-flow source or selected
clock is constructed here.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure GaussianCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M) {m : M → ℝ}
local notation "ν" => Measure.withDensity (riemannianVolumeMeasure I M g)
  (fun x => ENNReal.ofReal (m x))
/-- Actual source calibration energies control the second Gaussian potential integration. -/
theorem abs_gaussianCorrection_potential_transfer_le
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    [IsProbabilityMeasure ν]
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun j => χ j x) atTop (𝓝 1))
    (he : ∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)) ν)
    (he0 : Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x) ∂ν) atTop (𝓝 0))
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    {X Y : M → ℝ} (hX : ContMDiff I 𝓘(ℝ) ∞ X) (hY : ContMDiff I 𝓘(ℝ) ∞ Y)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (s : ℝ) (φ : C^∞⟮I, M; ℝ⟯) {C₀ C₁ A W : ℝ} (hW : 0 ≤ W)
    (hφW : ∀ x, |φ x| ≤ W)
    (hφ : Integrable (fun x => g.inner x (gradientFun g φ x) (gradientFun g φ x)) ν)
    (hcoef : ∀ x,
      |deriv (fun u => gaussianPlaneProfile a b s (u, Y x)) (X x)| ≤ C₀ ∧
      |deriv (fun u => gaussianPlaneProfile a b s (X x, u)) (Y x)| ≤ C₀ ∧
      |gaussianPlaneProfile a b s (X x, Y x)| ≤ C₀)
    (hcoefB : ∀ x,
      |deriv (fun u => gaussianPlaneProfile (deriv a) b s (u, Y x)) (X x)| ≤ C₁ ∧
      |deriv (fun u => gaussianPlaneProfile (deriv a) b s (X x, u)) (Y x)| ≤ C₁ ∧
      |gaussianPlaneProfile (deriv a) b s (X x, Y x)| ≤ C₁)
    (hcoefK : ∀ x,
      |deriv (fun u => gaussianPlaneProfile a (deriv b) s (u, Y x)) (X x)| ≤ C₁ ∧
      |deriv (fun u => gaussianPlaneProfile a (deriv b) s (X x, u)) (Y x)| ≤ C₁ ∧
      |gaussianPlaneProfile a (deriv b) s (X x, Y x)| ≤ C₁)
    (hB : ∀ x, g.inner x (B x) (B x) ≤ A ^ 2)
    (hK : ∀ x, g.inner x (K x) (K x) ≤ A ^ 2)
    (hBX : MemLp (fun x => mvfderiv I X x (B x) - 1) 2 ν)
    (hBY : MemLp (fun x => mvfderiv I Y x (B x)) 2 ν)
    (hBs : MemLp (fun x => weightedDivergence g m B x + X x / 2) 2 ν)
    (hKX : MemLp (fun x => mvfderiv I X x (K x)) 2 ν)
    (hKY : MemLp (fun x => mvfderiv I Y x (K x) - 1) 2 ν)
    (hKs : MemLp (fun x => weightedDivergence g m K x + Y x / 2) 2 ν)
    (hcB : Integrable (fun x => g.inner x ((LeviCivita g).toFun B x (B x))
      ((LeviCivita g).toFun B x (B x))) ν)
    (hcK : Integrable (fun x => g.inner x ((LeviCivita g).toFun K x (K x))
      ((LeviCivita g).toFun K x (K x))) ν) :
    let w := fun x => gaussianPlaneProfile a b s (X x, Y x)
    let Q : (x : M) → TangentSpace I x := fun x => (1 / 2 : ℝ) •
      (((mvfderiv I w x (B x) + w x * weightedDivergence g m B x) • B x +
        w x • ((LeviCivita g).toFun B x (B x))) +
       ((mvfderiv I w x (K x) + w x * weightedDivergence g m K x) • K x +
        w x • ((LeviCivita g).toFun K x (K x))))
    let E₂ :=
      (∫ x, (mvfderiv I X x (B x) - 1) ^ 2 ∂ν) +
        (∫ x, (mvfderiv I Y x (B x)) ^ 2 ∂ν) +
        (∫ x, (weightedDivergence g m B x + X x / 2) ^ 2 ∂ν) +
      (∫ x, (mvfderiv I X x (K x)) ^ 2 ∂ν) +
        (∫ x, (mvfderiv I Y x (K x) - 1) ^ 2 ∂ν) +
        (∫ x, (weightedDivergence g m K x + Y x / 2) ^ 2 ∂ν)
    let E₁ :=
      (∫ x, |mvfderiv I X x (B x) - 1| ∂ν) +
        (∫ x, |mvfderiv I Y x (B x)| ∂ν) +
        (∫ x, |weightedDivergence g m B x + X x / 2| ∂ν) +
      (∫ x, |mvfderiv I X x (K x)| ∂ν) +
        (∫ x, |mvfderiv I Y x (K x) - 1| ∂ν) +
        (∫ x, |weightedDivergence g m K x + Y x / 2| ∂ν)
    let Ec := (∫ x, g.inner x ((LeviCivita g).toFun B x (B x))
      ((LeviCivita g).toFun B x (B x)) ∂ν) + (∫ x, g.inner x ((LeviCivita g).toFun K x (K x))
      ((LeviCivita g).toFun K x (K x)) ∂ν)
    Integrable (fun x => mvfderiv I φ x (Q x)) ν ∧
      |(∫ x, mvfderiv I φ x (Q x) ∂ν) +
        (∫ x, φ x * ((1 / 2 : ℝ) * planeSecondSum (gaussianPlaneProfile a b s) (X x, Y x)) ∂ν)| ≤
        Real.sqrt (∫ x, g.inner x (gradientFun g φ x) (gradientFun g φ x) ∂ν) *
          Real.sqrt (3 * A ^ 2 * C₀ ^ 2 * E₂ + C₀ ^ 2 * Ec) + W * C₁ / 2 * E₁ := by
  have hm0 (x : M) := (hmpos x).ne'
  have hF : ContDiff ℝ ∞ (gaussianPlaneProfile a b s) :=
    (contDiff_gaussianPlaneProfile ha hb).comp (contDiff_const.prodMk contDiff_id)
  let w : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => gaussianPlaneProfile a b s (X x, Y x),
      hF.contMDiff.comp (hX.prodMk_space hY)⟩
  let Q : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => (1 / 2 : ℝ) •
      (((mvfderiv I w x (B x) + w x * weightedDivergence g m B x) • B x +
        w x • ((LeviCivita g).toFun B x (B x))) +
       ((mvfderiv I w x (K x) + w x * weightedDivergence g m K x) • K x +
        w x • ((LeviCivita g).toFun K x (K x)))), contMDiff_pairedHessianCorrection g hm hm0 w B K⟩
  let V := gaussianComparisonField ha hb hX hY B K s
  have hv := integrable_gaussianComparisonField_energy g ha hb hX hY B K s ν
    (fun x => (hcoefB x).2.2) (fun x => (hcoefK x).2.2) hB hK
  have h0 := hBX.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have h1 := hBY.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have h2 := hBs.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have h3 := hKX.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have h4 := hKY.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have h5 := hKs.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hd := integrable_weightedDivergence_gaussianComparisonField
    g m ha hb hca hcb hX hY B K s ν hcoefB hcoefK h0 h1 h2 h3 h4 h5
  have hr := gaussianComparisonField_divergence_error_budget
    g m ha hb hX hY B K s ν hcoefB hcoefK h0 h1 h2 h3 h4 h5
  have hG := (integrable_planeSecondSum_gaussianPlaneProfile_comp
    (μ := ν) ha hb hca hcb (hX.continuous.measurable.prodMk hY.continuous.measurable) s).const_mul
      (1 / 2 : ℝ)
  have herr := gaussianCorrection_energy_error_budget
    g hm hm0 ha hb hX hY B K s ν hcoef hB hK hBX hBY hBs hKX hKY hKs hcB hcK
  have hg := abs_integral_directionalDerivative_add_mul_le_of_capacity_l2
    g hm hmpos Q V χ hχc hχ0 hχ1 hlim he he0 hv.1 hd φ hφW hφ herr.1 hG
  refine ⟨hg.1, hg.2.trans ?_⟩
  have hb₁ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt herr.2)
    (Real.sqrt_nonneg (∫ x, g.inner x (gradientFun g φ x) (gradientFun g φ x) ∂ν))
  have hb₂ := mul_le_mul_of_nonneg_left hr.2 hW
  have hbudget := add_le_add hb₁ hb₂
  convert hbudget using 1
  simp only [← add_assoc]
  ring
end AnalyticMMP.TerminalMetric
