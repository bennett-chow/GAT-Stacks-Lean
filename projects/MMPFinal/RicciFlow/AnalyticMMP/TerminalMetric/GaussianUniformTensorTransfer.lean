/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianTensorTransfer
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianTransferError
import RicciFlow.Geometry.Measure.PlaneGradientEnergy
import RicciFlow.Analysis.Integration.FiniteErrorEnergy

/-!
# Gaussian tensor transfer from uniformly controlled source energies

The full profile-gradient domain is produced from the two coordinate
energies. Six actual L2 errors control all L1 calibration errors.
The signed terminal-tensor error is then bounded by an explicit envelope
of Hessian, total calibration and acceleration energies. Fixed energy
bounds remain visible and no selected-clock convergence is asserted.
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
variable (g : SmoothRiemannianMetric I M) {m : M → ℝ}
local notation "ν" => Measure.withDensity (riemannianVolumeMeasure I M g)
  (fun x => ENNReal.ofReal (m x))
/-- Actual source energies produce an explicit Gaussian tensor-transfer error envelope. -/
theorem abs_gaussian_positive_tensor_transfer_le_uniform_energy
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
    (s : ℝ) (φ : C^∞⟮I, M; ℝ⟯) {C₀ C₁ A W P N F : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hW : 0 ≤ W)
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
      ((LeviCivita g).toFun K x (K x))) ν)
    (hBgrad : ∀ x, B x = gradientFun g X x)
    (S : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (hS : ∀ x, (S x).IsPosSemidef)
    (hSB : AEStronglyMeasurable (fun x => S x (B x) (B x)) ν)
    (hidentity : ∀ x, S x (B x) (B x) =
      g.inner x (B x) (B x) - 2 * metricRicciAt g x (fun _ : Fin 2 => B x) -
        (hessFun g φ x (B x) (B x) + hessFun g φ x (K x) (K x)) / 2)
    (htr : Integrable (fun x => LinearMap.trace ℝ (TangentSpace I x)
      ((tangentMetricData g x).metric.sharp.toLinearMap.comp (S x))) ν)
    (hH : Integrable (fun x => normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X hX x)) ν)
    (hRic : Integrable (fun x => metricRicciAt g x (fun _ : Fin 2 => B x)) ν)
    (hXe : Integrable (fun x => g.inner x (gradientFun g X x) (gradientFun g X x)) ν)
    (hYe : Integrable (fun x => g.inner x (gradientFun g Y x) (gradientFun g Y x)) ν)
    (hmE : Integrable (fun x => g.inner x (gradientFun g m x) (gradientFun g m x) /
      (m x) ^ 2) ν)
    (hφE : (∫ x, g.inner x (gradientFun g φ x) (gradientFun g φ x) ∂ν) ≤ P)
    (hXY : (∫ x, g.inner x (gradientFun g X x) (gradientFun g X x) ∂ν) +
      (∫ x, g.inner x (gradientFun g Y x) (gradientFun g Y x) ∂ν) ≤ N)
    (hmB : (∫ x, g.inner x (gradientFun g m x) (gradientFun g m x) / (m x) ^ 2 ∂ν) ≤ F) :
    let w := fun x => gaussianPlaneProfile a b s (X x, Y x)
    let E₂ :=
      (∫ x, (mvfderiv I X x (B x) - 1) ^ 2 ∂ν) +
        (∫ x, (mvfderiv I Y x (B x)) ^ 2 ∂ν) +
        (∫ x, (weightedDivergence g m B x + X x / 2) ^ 2 ∂ν) +
      (∫ x, (mvfderiv I X x (K x)) ^ 2 ∂ν) +
        (∫ x, (mvfderiv I Y x (K x) - 1) ^ 2 ∂ν) +
        (∫ x, (weightedDivergence g m K x + Y x / 2) ^ 2 ∂ν)
    let Ec := (∫ x, g.inner x ((LeviCivita g).toFun B x (B x))
      ((LeviCivita g).toFun B x (B x)) ∂ν) + (∫ x, g.inner x ((LeviCivita g).toFun K x (K x))
      ((LeviCivita g).toFun K x (K x)) ∂ν)
    let EH := ∫ x, normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X hX x) ∂ν
    Integrable (fun x => w x * S x (B x) (B x)) ν ∧
      |(∫ x, w x * S x (B x) (B x) ∂ν) - (∫ x, w x ∂ν) +
        (∫ x, φ x * ((1 / 2 : ℝ) * planeSecondSum (gaussianPlaneProfile a b s) (X x, Y x)) ∂ν)| ≤
        gaussianTransferError (Module.finrank ℝ E : ℝ) C₀ C₁ A W P (2 * C₀ ^ 2 * N) F EH E₂ Ec := by
  have hF : ContDiff ℝ ∞ (gaussianPlaneProfile a b s) :=
    (contDiff_gaussianPlaneProfile ha hb).comp (contDiff_const.prodMk contDiff_id)
  let Xb : C^∞⟮I, M; ℝ⟯ := ⟨X, hX⟩
  let Yb : C^∞⟮I, M; ℝ⟯ := ⟨Y, hY⟩
  have hw := integrable_planeProfile_gradient_energy g ν Xb Yb hF
    (fun x => (hcoef x).1) (fun x => (hcoef x).2.1) hXe hYe
  have hwB : (∫ x, g.inner x
      (gradientFun g (fun y => gaussianPlaneProfile a b s (X y, Y y)) x)
      (gradientFun g (fun y => gaussianPlaneProfile a b s (X y, Y y)) x) ∂ν) ≤
      2 * C₀ ^ 2 * N := by
    apply hw.2.trans
    calc
      _ = 2 * C₀ ^ 2 * ((∫ x, g.inner x (gradientFun g X x)
          (gradientFun g X x) ∂ν) +
          (∫ x, g.inner x (gradientFun g Y x) (gradientFun g Y x) ∂ν)) := by
        dsimp only [Xb, Yb, ContMDiffMap.coeFn_mk]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hXY (mul_nonneg (by norm_num) (sq_nonneg C₀))
  let e : Fin 6 → M → ℝ := ![
    (fun x => mvfderiv I X x (B x) - 1),
    (fun x => mvfderiv I Y x (B x)),
    (fun x => weightedDivergence g m B x + X x / 2),
    (fun x => mvfderiv I X x (K x)),
    (fun x => mvfderiv I Y x (K x) - 1),
    (fun x => weightedDivergence g m K x + Y x / 2)]
  have hei : ∀ j ∈ Finset.univ, MemLp (e j) 2 ν := by
    intro j _
    fin_cases j
    · exact hBX
    · exact hBY
    · exact hBs
    · exact hKX
    · exact hKY
    · exact hKs
  have hcal := sum_integral_abs_le_sqrt_card_mul_sqrt_energy Finset.univ e hei
  have hfirst : (∫ x, |e 0 x| ∂ν) ≤ ∑ j : Fin 6, ∫ x, |e j x| ∂ν :=
    Finset.single_le_sum (f := fun j : Fin 6 => ∫ x, |e j x| ∂ν)
      (fun j _ => integral_nonneg fun x => abs_nonneg (e j x))
      (Finset.mem_univ 0)
  simp only [Fin.sum_univ_six, e, Matrix.cons_val_zero,
    Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hcal hfirst
  have ht := abs_gaussian_positive_tensor_transfer_le g hm hmpos
    χ hχc hχ0 hχ1 hlim he he0 ha hb hca hcb hX hY B K s φ hC₀ hW hφW hφ
    hcoef hcoefB hcoefK hB hK hBX hBY hBs hKX hKY hKs hcB hcK hBgrad
    S hS hSB hidentity htr hH hRic hw.1 hmE
  exact ⟨ht.1, ht.2.trans
    (gaussian_transfer_bound_le_error hC₀ hC₁ hW hφE hwB hmB hfirst hcal)⟩
end AnalyticMMP.TerminalMetric
