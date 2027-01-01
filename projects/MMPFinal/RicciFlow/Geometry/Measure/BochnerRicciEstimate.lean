/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.DirectionalPairingEnergy
import RicciFlow.Geometry.Measure.LaplacianPairingEnergy
import RicciFlow.Geometry.Measure.HessianScalarEnergy
import RicciFlow.Geometry.Measure.BochnerRicciIntegral

/-!
# Quantitative Ricci transfer from actual geometric energies

Finite Hessian, profile-gradient and normalized-density-gradient energies
produce every integration domain in the Bochner Ricci transfer, assuming
integrability of the actual Ricci contraction and capacity cutoffs.
The resulting bound tends to zero as Hessian energy vanishes with the
other energies and coefficient bounds uniform. Actual KRF estimates
are not supplied by this fixed-source theorem.
-/

noncomputable section
open MeasureTheory
namespace MeasureTheory
private theorem abs_integral_bounded_mul_energy_le
    {S : Type*} [MeasurableSpace S] {μ : Measure S} {w e : S → ℝ} {W : ℝ}
    (he : Integrable e μ) (he0 : ∀ x, 0 ≤ e x)
    (hw : AEStronglyMeasurable w μ) (hwW : ∀ x, |w x| ≤ W) :
    |∫ x, w x * e x ∂μ| ≤ W * (∫ x, e x ∂μ) := by
  have hi := he.bdd_mul hw
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hwW x)
  calc
    _ ≤ ∫ x, |w x * e x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, W * e x ∂μ := integral_mono hi.abs (he.const_mul W) fun x => by
      rw [abs_mul, abs_of_nonneg (he0 x)]
      exact mul_le_mul_of_nonneg_right (hwW x) (he0 x)
    _ = _ := integral_const_mul _ _
end MeasureTheory

private theorem abs_five_term_transfer_le (a b c d e : ℝ) :
    |a - b - (1 / 2 : ℝ) * c + d - e| ≤
      |a| + |b| + (1 / 2 : ℝ) * |c| + |d| + |e| := by
  have h1 := abs_sub (a - b - (1 / 2 : ℝ) * c + d) e
  have h2 := abs_add_le (a - b - (1 / 2 : ℝ) * c) d
  have h3 := abs_sub (a - b) ((1 / 2 : ℝ) * c)
  have h4 := abs_sub a b
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h3
  linarith

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Geometric energies produce all Ricci transfer domains and an explicit small-Hessian bound. -/
theorem abs_integral_gradientRicci_le_of_capacity_energy
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (w X : C^∞⟮I, M; ℝ⟯) {W A : ℝ}
    (hW : 0 ≤ W) (hw : ∀ x, |w x| ≤ W)
    (hX : ∀ x, g.inner x (gradientFun g X x) (gradientFun g X x) ≤ A ^ 2)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1) :
    let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
    let EH := ∫ x, normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x) ∂ν
    let Ew := ∫ x, g.inner x (gradientFun g w x) (gradientFun g w x) ∂ν
    let Im := ∫ x, g.inner x (gradientFun g m x) (gradientFun g m x) / (m x) ^ 2 ∂ν
    (∀ᵐ x ∂ν, Tendsto (fun j => χ j x) atTop (𝓝 1)) →
    (∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)) ν) →
    Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x) ∂ν) atTop (𝓝 0) →
    Integrable (fun x => normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x)) ν →
    Integrable (fun x => metricRicciAt g x (fun _ : Fin 2 => gradientFun g X x)) ν →
    Integrable (fun x => g.inner x (gradientFun g w x) (gradientFun g w x)) ν →
    Integrable (fun x => g.inner x (gradientFun g m x) (gradientFun g m x) / (m x) ^ 2) ν →
    Integrable (fun x => w x * metricRicciAt g x
      (fun _ : Fin 2 => gradientFun g X x)) ν ∧
    |∫ x, w x * metricRicciAt g x (fun _ : Fin 2 => gradientFun g X x) ∂ν| ≤
      W * (1 + (Module.finrank ℝ E : ℝ)) * EH +
      (1 / 2 : ℝ) * Real.sqrt Ew * Real.sqrt (4 * A ^ 2 * EH) +
      Real.sqrt ((Module.finrank ℝ E : ℝ) * EH) * Real.sqrt (A ^ 2 * Ew) +
      Real.sqrt Im * Real.sqrt (2 * W ^ 2 * A ^ 2 * (1 + (Module.finrank ℝ E : ℝ)) * EH) := by
  dsimp only
  intro hlim he he0 hH hR hwE hmE
  let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  let u : C^∞⟮I, M; ℝ⟯ := ⟨normGradSqFun g X, normGradSqFun_contMDiff g X.contMDiff⟩
  let F := bochnerRicciFlux g w X
  have hu := integrable_normGradSq_gradient_energy_of_hessian_energy g X ν hX hH
  have hl := integrable_laplacian_sq_of_hessian_energy g X ν hH
  have hF := integrable_bochnerRicciFlux_energy_of_hessian_energy g w X ν hw hX hH
  have hwm : AEStronglyMeasurable (w : M → ℝ) ν :=
    w.contMDiff.continuous.measurable.aestronglyMeasurable
  have hwb : ∀ᵐ x ∂ν, ‖w x‖ ≤ W :=
    Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hw x
  have hWH := hH.bdd_mul hwm hwb
  have hWR := hR.bdd_mul hwm hwb
  have hWL := hl.1.bdd_mul hwm hwb
  have hP := integrable_directionalDerivative_of_two_energies g w (gradG g u) ν hwE hu.1
  have hQ := integrable_laplacian_mul_directionalDerivative_of_energy
    g X w (gradG g X) ν hX hl.1 hwE
  have hZ := integrable_normalizedDensityDerivative_of_energy g hm
    (fun x => ne_of_gt (hmpos x)) F ν hmE hF.1
  have hid := integral_gradientRicci_eq_of_capacity g hm hmpos w X χ
    hχc hχ0 hχ1 hlim he he0 hF.1 hWH hWR hWL hP.1 hQ.1 hZ.1
  refine ⟨hWR, ?_⟩
  have bH := MeasureTheory.abs_integral_bounded_mul_energy_le hH
    (fun x => normSq0S_nonneg g x 2 _) hwm hw
  have bL := (MeasureTheory.abs_integral_bounded_mul_energy_le hl.1
    (fun x => sq_nonneg (ΔG g X x)) hwm hw).trans
      (mul_le_mul_of_nonneg_left hl.2 hW)
  have bP := (abs_integral_le_integral_abs.trans hP.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu.2) (Real.sqrt_nonneg _))
  have bQ := (abs_integral_le_integral_abs.trans hQ.2).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hl.2) (Real.sqrt_nonneg _))
  have bZ := (abs_integral_le_integral_abs.trans hZ.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hF.2) (Real.sqrt_nonneg _))
  rw [hid]
  have ht := abs_five_term_transfer_le
    (∫ x, w x * (ΔG g X x) ^ 2 ∂ν)
    (∫ x, w x * normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x) ∂ν)
    (∫ x, mvfderiv I w x (gradientFun g (normGradSqFun g X) x) ∂ν)
    (∫ x, ΔG g X x * mvfderiv I w x (gradientFun g X x) ∂ν)
    (∫ x, mvfderiv I m x (F x) / m x ∂ν)
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add bL bH)
    (mul_le_mul_of_nonneg_left bP (by norm_num : (0 : ℝ) ≤ 1 / 2))) bQ) bZ
  simp only [grad_g_apply,
    DifferentialGeometry.Geometry.Connection.gradient_eq_gradFun] at hsum ht ⊢
  dsimp only [ν, u] at hsum ht ⊢
  exact ht.trans (by convert hsum using 1; ring)
end DifferentialGeometry.Integral.Measure

