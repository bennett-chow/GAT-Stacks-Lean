/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LocalGradientNormVariation
import CheegerColdingNaber.Analysis.Elliptic.LocalGradientNormL1Density
import CheegerColdingNaber.Analysis.SpecialFunctions.PowerOscillation
import CheegerColdingNaber.Analysis.Elliptic.LocalWeightedHessian
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Gradient-energy oscillation controls the actual scalar Laplacian absolute density. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature
  Geometry.Riemannian.VolumeComparison Tensor0SBundle Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Gradient-energy oscillation from the original harmonic data controls the
absolute scalar Laplacian density through an actual supplied cutoff. -/
theorem integral_abs_gradient_norm_density_le_of_gradient_energy_oscillation
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} {U A K : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ricciBoundedBelowOn g U (-κ))
    (η : C^∞⟮I, M; ℝ⟯) (hA : MeasurableSet A) (hK : IsCompact K) (hKU : K ⊆ U)
    (hηK : tsupport (η : M → ℝ) ⊆ K)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1) (hηA : ∀ x ∈ A, 1 ≤ η x)
    {D : ℝ} (hΔ : ∀ x ∈ K, |ΔG g η x| ≤ D) {ε : ℝ}
    (henergy : (∫ x in K, |normGradSqFun g u x - 1| ∂riemannianVolumeMeasure I M g) ≤
      ε * (riemannianVolumeMeasure I M g).real K) :
        (∫ x in A, |(normSq0S g x 2 (hessTensorAt g u x) +
        ricciTensor g x (gradFun g u x) (gradFun g u x) -
        normGradSqFun g (fun y => Real.sqrt (normGradSqFun g u y)) x) /
        Real.sqrt (normGradSqFun g u x)|
        ∂riemannianVolumeMeasure I M g) ≤
      (D * ε + (2 * κ) * (1 + ε)) * (riemannianVolumeMeasure I M g).real K := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let e := normGradSqFun g u
  let q := fun x => Real.sqrt (e x)
  have hm := integral_abs_gradient_norm_density_le_of_contMDiffOn_harmonic_cutoff
    g hU hu hharm hκ hRic η hA hK hKU hηK hη0 hη1 hηA hΔ 1
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simpa only [Measure.restrict_empty, integral_zero_measure, mul_zero,
      add_zero, measureReal_empty] using hm
  have hD : 0 ≤ D := (abs_nonneg _).trans (hΔ x₀ hx₀)
  have h2κ : 0 ≤ 2 * κ := mul_nonneg (by norm_num) hκ
  have he : ContinuousOn e K :=
    (contMDiffOn_inner_gradFun g hU hu hu).continuousOn.mono hKU
  have hq : ContinuousOn q K := he.sqrt
  have heint : IntegrableOn (fun x => |e x - 1|) K μ :=
    (he.sub continuousOn_const).abs.integrableOn_compact hK
  have hqint : IntegrableOn q K μ := hq.integrableOn_compact hK
  have hpoint (x : M) : |q x - 1| ≤ |e x - 1| := by
    have hh := Real.abs_rpow_sub_one_mono_exponent (Real.sqrt_nonneg (e x))
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)
    rw [Real.rpow_one, Real.rpow_two, Real.sq_sqrt (normGradSqFun_nonneg g u x)] at hh
    exact hh
  have hosc : (∫ x in K, |q x - 1| ∂μ) ≤ ∫ x in K, |e x - 1| ∂μ :=
    integral_mono ((hq.sub continuousOn_const).abs.integrableOn_compact hK) heint hpoint
  have hi1 : IntegrableOn (fun _ : M => (1 : ℝ)) K μ :=
    integrableOn_const hK.measure_lt_top.ne
  have hqbound : (∫ x in K, q x ∂μ) ≤ μ.real K + ∫ x in K, |e x - 1| ∂μ := by
    calc
      _ ≤ ∫ x in K, 1 + |e x - 1| ∂μ := by
        apply integral_mono hqint (hi1.add heint)
        intro x
        change q x ≤ 1 + |e x - 1|
        linarith [le_abs_self (q x - 1), hpoint x]
      _ = _ := by
        rw [integral_add hi1 heint, setIntegral_const]
        simp only [smul_eq_mul, mul_one]
  change _ ≤ D * (∫ x in K, |q x - 1| ∂μ) + (2 * κ) * ∫ x in K, q x ∂μ at hm
  change (∫ x in K, |e x - 1| ∂μ) ≤ ε * μ.real K at henergy
  calc
    _ ≤ D * (∫ x in K, |q x - 1| ∂μ) + (2 * κ) * ∫ x in K, q x ∂μ := hm
    _ ≤ D * (ε * μ.real K) + (2 * κ) * (μ.real K + ε * μ.real K) :=
      add_le_add (mul_le_mul_of_nonneg_left (hosc.trans henergy) hD)
        (mul_le_mul_of_nonneg_left (hqbound.trans (add_le_add le_rfl henergy)) h2κ)
    _ = _ := by ring

/-- Conditional averages retain only a relative volume ratio; no absolute
noncollapse assumption is needed. -/
theorem integral_cond_abs_gradient_norm_density_le_of_gradient_energy_oscillation
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} {U A K : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ricciBoundedBelowOn g U (-κ))
    (η : C^∞⟮I, M; ℝ⟯) (hA : MeasurableSet A) (hK : IsCompact K) (hKU : K ⊆ U)
    (hηK : tsupport (η : M → ℝ) ⊆ K)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1) (hηA : ∀ x ∈ A, 1 ≤ η x)
    {D : ℝ} (hΔ : ∀ x ∈ K, |ΔG g η x| ≤ D) (hA0 : riemannianVolumeMeasure I M g A ≠ 0) :
    let μ := riemannianVolumeMeasure I M g
    (∫ x, |(normSq0S g x 2 (hessTensorAt g u x) +
        ricciTensor g x (gradFun g u x) (gradFun g u x) -
        normGradSqFun g (fun y => Real.sqrt (normGradSqFun g u y)) x) /
        Real.sqrt (normGradSqFun g u x)| ∂μ[|A]) ≤
      μ.real K / μ.real A *
        (D * (∫ x, |normGradSqFun g u x - 1| ∂μ[|K]) +
          (2 * κ) * (1 + ∫ x, |normGradSqFun g u x - 1| ∂μ[|K])) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let err := ∫ x, |normGradSqFun g u x - 1| ∂μ[|K]
  have hAK : A ⊆ K := by
    intro x hx
    by_contra hn
    have hz : η x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hηK h))
    linarith [hηA x hx]
  have hK0 : μ K ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hA0).trans_le (measure_mono hAK))
  have hKr : (μ K).toReal ≠ 0 := (ENNReal.toReal_pos hK0 hK.measure_lt_top.ne).ne'
  have hmean (S : Set M) (f : M → ℝ) :
      (∫ x, f x ∂μ[|S]) = (μ S).toReal⁻¹ * ∫ x in S, f x ∂μ := by
    simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  have henergy : (∫ x in K, |normGradSqFun g u x - 1| ∂μ) ≤ err * μ.real K := by
    dsimp only [err]
    rw [hmean]
    change _ ≤ ((μ K).toReal⁻¹ * _) * (μ K).toReal
    rw [mul_right_comm, inv_mul_cancel₀ hKr, one_mul]
  have hb := integral_abs_gradient_norm_density_le_of_gradient_energy_oscillation
    g hU hu hharm hκ hRic η hA hK hKU hηK hη0 hη1 hηA hΔ henergy
  change (∫ x, |(normSq0S g x 2 (hessTensorAt g u x) +
        ricciTensor g x (gradFun g u x) (gradFun g u x) -
        normGradSqFun g (fun y => Real.sqrt (normGradSqFun g u y)) x) /
        Real.sqrt (normGradSqFun g u x)| ∂μ[|A]) ≤
      μ.real K / μ.real A * (D * err + (2 * κ) * (1 + err))
  change (∫ x in A, |(normSq0S g x 2 (hessTensorAt g u x) +
        ricciTensor g x (gradFun g u x) (gradFun g u x) -
        normGradSqFun g (fun y => Real.sqrt (normGradSqFun g u y)) x) /
        Real.sqrt (normGradSqFun g u x)| ∂μ) ≤
      (D * err + (2 * κ) * (1 + err)) * μ.real K at hb
  rw [hmean]
  calc
    _ ≤ (μ A).toReal⁻¹ * ((D * err + (2 * κ) * (1 + err)) * μ.real K) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ENNReal.toReal_nonneg)
    _ = _ := by simp only [div_eq_mul_inv, Measure.real]; ring

end DifferentialGeometry
