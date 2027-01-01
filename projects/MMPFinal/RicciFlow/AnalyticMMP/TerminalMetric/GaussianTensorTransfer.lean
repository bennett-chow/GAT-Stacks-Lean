/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.PositiveTensorFirstOrder
import RicciFlow.Geometry.Measure.BochnerRicciEstimate
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianPotentialTransfer

/-!
# Quantitative Gaussian transfer for an actual positive terminal tensor

The actual positive tensor relation, Ricci contraction and Gaussian
potential pairing are joined on one weighted source. The scalar mass
error is tied to the same gradient coordinate. All error terms remain
explicit; no selected clock or singular-flow input is constructed.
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
/-- Positive trace and actual source energies give the quantitative Gaussian action transfer. -/
theorem abs_gaussian_positive_tensor_transfer_le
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
    (s : ℝ) (φ : C^∞⟮I, M; ℝ⟯) {C₀ C₁ A W : ℝ} (hC₀ : 0 ≤ C₀) (hW : 0 ≤ W)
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
    (hwE : Integrable (fun x => g.inner x
      (gradientFun g (fun y => gaussianPlaneProfile a b s (X y, Y y)) x)
      (gradientFun g (fun y => gaussianPlaneProfile a b s (X y, Y y)) x)) ν)
    (hmE : Integrable (fun x => g.inner x (gradientFun g m x) (gradientFun g m x) /
      (m x) ^ 2) ν) :
    let w := fun x => gaussianPlaneProfile a b s (X x, Y x)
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
    let EH := ∫ x, normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X hX x) ∂ν
    let Ew := ∫ x, g.inner x (gradientFun g w x) (gradientFun g w x) ∂ν
    let Im := ∫ x, g.inner x (gradientFun g m x) (gradientFun g m x) / (m x) ^ 2 ∂ν
    let d := (Module.finrank ℝ E : ℝ)
    let ERic := C₀ * (1 + d) * EH +
      (1 / 2 : ℝ) * Real.sqrt Ew * Real.sqrt (4 * A ^ 2 * EH) +
      Real.sqrt (d * EH) * Real.sqrt (A ^ 2 * Ew) +
      Real.sqrt Im * Real.sqrt (2 * C₀ ^ 2 * A ^ 2 * (1 + d) * EH)
    Integrable (fun x => w x * S x (B x) (B x)) ν ∧
      |(∫ x, w x * S x (B x) (B x) ∂ν) - (∫ x, w x ∂ν) +
        (∫ x, φ x * ((1 / 2 : ℝ) * planeSecondSum (gaussianPlaneProfile a b s) (X x, Y x)) ∂ν)| ≤
        C₀ * (∫ x, |mvfderiv I X x (B x) - 1| ∂ν) + 2 * ERic +
        (Real.sqrt (∫ x, g.inner x (gradientFun g φ x) (gradientFun g φ x) ∂ν) *
          Real.sqrt (3 * A ^ 2 * C₀ ^ 2 * E₂ + C₀ ^ 2 * Ec) + W * C₁ / 2 * E₁) := by
  have hF : ContDiff ℝ ∞ (gaussianPlaneProfile a b s) :=
    (contDiff_gaussianPlaneProfile ha hb).comp (contDiff_const.prodMk contDiff_id)
  let w : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => gaussianPlaneProfile a b s (X x, Y x),
      hF.contMDiff.comp (hX.prodMk_space hY)⟩
  let Xb : C^∞⟮I, M; ℝ⟯ := ⟨X, hX⟩
  have hw (x : M) : |w x| ≤ C₀ := (hcoef x).2.2
  have hwm := w.contMDiff.continuous.measurable.aestronglyMeasurable (μ := ν)
  have hbe : Integrable (fun x => g.inner x (B x) (B x)) ν := by
    apply (integrable_const (A ^ 2)).mono'
      (contMDiff_metric_inner g B B).continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x (B x))]
        using hB x
  have hpot := abs_gaussianCorrection_potential_transfer_le g hm hmpos
    χ hχc hχ0 hχ1 hlim he he0 ha hb hca hcb hX hY B K s φ hW hφW hφ
    hcoef hcoefB hcoefK hB hK hBX hBY hBs hKX hKY hKs hcB hcK
  have hid := integral_positive_tensor_eq_firstOrder_of_integrable_pairing
    g hm hmpos w φ B K hw hB hK S hS hidentity χ hχc hχ0 hχ1 hlim he he0
    hSB htr hbe hRic hφ hpot.1
  have hterm := (integrable_weighted_positive_bilinear_of_trace g ν S hS B w
    hSB hwm hw hB htr).1
  have hgB (x : M) : g.inner x (gradientFun g Xb x) (gradientFun g Xb x) ≤ A ^ 2 := by
    change g.inner x (gradientFun g X x) (gradientFun g X x) ≤ A ^ 2
    simpa only [hBgrad] using hB x
  have hgRic : Integrable (fun x => metricRicciAt g x
      (fun _ : Fin 2 => gradientFun g Xb x)) ν := by
    change Integrable (fun x => metricRicciAt g x
      (fun _ : Fin 2 => gradientFun g X x)) ν
    simpa only [hBgrad] using hRic
  have hric := abs_integral_gradientRicci_le_of_capacity_energy g hm hmpos
    w Xb hC₀ hw hgB χ hχc hχ0 hχ1 hlim he he0 hH hgRic hwE hmE
  have hmass0 := hBX.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hmass := hmass0.bdd_mul hwm
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hw x)
  have hmtr := hbe.bdd_mul hwm
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hw x)
  have hwi : Integrable (fun x => w x) ν :=
    integrable_gaussianPlaneProfile_comp (μ := ν) ha hb hca hcb
    (hX.continuous.measurable.prodMk hY.continuous.measurable) s
  have hnorm (x : M) : mvfderiv I X x (B x) = g.inner x (B x) (B x) := by
    rw [← inner_gradientFun, ← hBgrad x]
  have hbmass : |(∫ x, w x * g.inner x (B x) (B x) ∂ν) - (∫ x, w x ∂ν)| ≤
      C₀ * (∫ x, |mvfderiv I X x (B x) - 1| ∂ν) := by
    calc
      _ = |∫ x, w x * (mvfderiv I X x (B x) - 1) ∂ν| := by
        rw [← integral_sub hmtr hwi]
        congr 1
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by dsimp only; rw [hnorm]; ring
      _ ≤ ∫ x, |w x * (mvfderiv I X x (B x) - 1)| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ x, C₀ * |mvfderiv I X x (B x) - 1| ∂ν :=
        integral_mono hmass.abs (hmass0.abs.const_mul C₀) fun x => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hw x) (abs_nonneg _)
      _ = _ := integral_const_mul _ _
  refine ⟨hterm, ?_⟩
  have htriangle (u r v z p : ℝ) : |u - 2 * r + v - z + p| ≤
      |u - z| + 2 * |r| + |v + p| := by
    have h1 := abs_add_le (u - z - 2 * r) (v + p)
    have h2 := abs_sub (u - z) (2 * r)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
    have hh : u - 2 * r + v - z + p = (u - z - 2 * r) + (v + p) := by ring
    rw [hh]
    linarith
  have ht := htriangle
    (∫ x, w x * g.inner x (B x) (B x) ∂ν)
    (∫ x, w x * metricRicciAt g x (fun _ : Fin 2 => B x) ∂ν)
    (∫ x, mvfderiv I φ x ((1 / 2 : ℝ) •
      (((mvfderiv I w x (B x) + w x * weightedDivergence g m B x) • B x +
        w x • ((LeviCivita g).toFun B x (B x))) +
       ((mvfderiv I w x (K x) + w x * weightedDivergence g m K x) • K x +
        w x • ((LeviCivita g).toFun K x (K x))))) ∂ν)
    (∫ x, w x ∂ν)
    (∫ x, φ x * ((1 / 2 : ℝ) * planeSecondSum (gaussianPlaneProfile a b s) (X x, Y x)) ∂ν)
  have hr := hric.2
  have hBXb (x : M) : gradientFun g Xb x = B x := (hBgrad x).symm
  simp only [hBXb] at hr
  have htotal := ht.trans (add_le_add (add_le_add hbmass
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2))) hpot.2)
  rw [← hid] at htotal
  exact htotal
end AnalyticMMP.TerminalMetric
