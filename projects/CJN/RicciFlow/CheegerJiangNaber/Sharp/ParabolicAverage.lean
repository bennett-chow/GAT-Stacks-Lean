/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.HeatWeightedAverage
import RicciFlow.CheegerJiangNaber.Heat.GaussianLower

/-! The parabolic time powers cancel between the Gaussian lower density and
the actual noncollapse volume, giving a uniform normalized energy estimate. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Integral.Measure Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual normalized Poisson energy is bounded uniformly in time by the
heat-energy budget, with an explicit constant depending only on n,C,R,v.
The volume hypothesis is the concrete noncollapse of this averaging ball. -/
theorem EntropyCutoff.average_sharpPoissonEnergy_le_of_gaussian
    {p : M} {δ Ccut C : ℝ} (A : EntropyCutoff g p δ Ccut) (K : PositiveHeatKernel g)
    (hg : RiemannianMetricComplete g) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {s R v η : ℝ} (hs : 0 < s) (hR : 0 < R) (hv : 0 < v) (x : M)
    (hinner : riemannianBallOf g x (R * Real.sqrt s) ⊆ riemannianBallOf g p δ⁻¹)
    (hlog : ∀ y ∈ riemannianBallOf g x (R * Real.sqrt s),
      GaussianLogBoundsAt g (Module.finrank ℝ E) K.density C s x y)
    (hvol : v * s ^ ((Module.finrank ℝ E : ℝ) / 2) ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g x (R * Real.sqrt s)))
    (hbudget : (∫ y, sharpPoissonEnergy g (Module.finrank ℝ E) δ h y * A.value y
      ∂kernelMeasure g K.density s x) ≤ η) :
    (∫ y, sharpPoissonEnergy g (Module.finrank ℝ E) δ h y
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (R * Real.sqrt s)]) ≤
        (gaussianLowerCoefficient (Module.finrank ℝ E) C R * v)⁻¹ * η := by
  let n := Module.finrank ℝ E
  let q := gaussianLowerCoefficient n C R
  let V := (riemannianVolumeMeasure I M g).real (riemannianBallOf g x (R * Real.sqrt s))
  have hq : 0 < q := gaussianLowerCoefficient_pos n C R
  have hL : 0 < q * s ^ (-(n : ℝ) / 2) := mul_pos hq (Real.rpow_pos_of_pos hs _)
  have htransfer := A.average_sharpPoissonEnergy_le_heatIntegral K hg hh hRic hs
    (mul_pos hR (Real.sqrt_pos.mpr hs)) hL x x hinner
    (fun y hy => K.density_lower_on_parabolicBall n hs hy (hlog y hy))
  have hprod : q * v ≤ (q * s ^ (-(n : ℝ) / 2)) * V := by
    have hb := mul_le_mul_of_nonneg_left hvol hL.le
    have he : (q * s ^ (-(n : ℝ) / 2)) * (v * s ^ ((n : ℝ) / 2)) = q * v := by
      rw [neg_div, Real.rpow_neg hs.le]
      have hp : s ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
      field_simp
    exact he.symm.trans_le hb
  have hinv : ((q * s ^ (-(n : ℝ) / 2)) * V)⁻¹ ≤ (q * v)⁻¹ :=
    (inv_le_inv₀ ((mul_pos hq hv).trans_le hprod) (mul_pos hq hv)).mpr hprod
  have hI0 : 0 ≤ ∫ y, sharpPoissonEnergy g n δ h y * A.value y
      ∂kernelMeasure g K.density s x :=
    integral_nonneg (fun y => mul_nonneg
      (sharpPoissonEnergy_nonneg g (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)) δ hRic h y)
      (A.nonneg y))
  exact htransfer.trans ((mul_le_mul_of_nonneg_right hinv hI0).trans
    (mul_le_mul_of_nonneg_left hbudget (inv_nonneg.mpr (mul_pos hq hv).le)))

end CheegerJiangNaber
