/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadCenterChargeRadiusStatement
import RicciFlow.Bamler.Structure.BadCenterChargeBranchBox
import RicciFlow.Bamler.Structure.BadCenterChargeSaturation
import RicciFlow.Bamler.Structure.BadCenterChargeDomination
import RicciFlow.Bamler.Structure.BadCenterChargeShare
import RicciFlow.Bamler.Structure.BadCenterChargeBox
import RicciFlow.Bamler.Structure.BadCenterChargeDepth
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingStoppingCost

/-! # One charged radius at every transformed stop

Proof of `ChargedRadiusAtStopStatement`. The saturated stopping cost exceeds
the pole-kernel charge by at most `2β`; the dyadic annulus domination with a
Gaussian tail below a fixed physical radius leaves one dyadic ball carrying a
fixed share, and the branch determinant growth matches it with the projected
fivefold box.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Geometry.Operator RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    MeasurableSpace X.data.M := borel _
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    BorelSpace X.data.M := ⟨rfl⟩

/-- The annulus weights are the dyadic Gaussian weights with rate
`α / (144 (1 - α/2))`. -/
theorem annulusGaussianWeight_eq_dyadicGaussianWeight (α L₀ : ℝ) (j : ℕ) :
    annulusGaussianWeight α L₀ j = dyadicGaussianWeight (α / (144 * (1 - α / 2))) L₀ j := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [annulusGaussianWeight, dyadicGaussianWeight]
    congr 1
    ring

section UniformKernelPower
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal

private theorem exists_stopping_window_transport_fraction {c₀ lam : ℝ}
    (hc₀ : 0 < c₀) (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ ζ : ℝ, ζ ∈ Ioc (0 : ℝ) 1 ∧ ζ ^ 2 ≤ c₀ / 2 ∧
      64 * (lam / (1 - lam)) * (kernelProfileLipschitz 4 1 (-1) : ℝ) ^ 2 * ζ ^ 2 / c₀ ≤ 1 := by
  let B := 64 * (lam / (1 - lam)) * (kernelProfileLipschitz 4 1 (-1) : ℝ) ^ 2
  have hB : 0 ≤ B := by
    exact mul_nonneg (mul_nonneg (by norm_num)
      (div_nonneg hlam.1.le (sub_pos.mpr hlam.2).le)) (sq_nonneg _)
  have hden : 0 < 2 * (B + 1) := by positivity
  let ζ := min (1 / 2 : ℝ) (Real.sqrt (c₀ / (2 * (B + 1))))
  have hζ : 0 < ζ := lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hc₀ hden))
  have hsq : ζ ^ 2 ≤ c₀ / (2 * (B + 1)) := by
    have hh := (sq_le_sq₀ hζ.le (Real.sqrt_nonneg _)).mpr (min_le_right _ _)
    rwa [Real.sq_sqrt (div_nonneg hc₀.le hden.le)] at hh
  have hsq' : ζ ^ 2 ≤ c₀ / 2 := hsq.trans
    (div_le_div_of_nonneg_left hc₀.le (by norm_num : (0 : ℝ) < 2)
      (by linarith only [hB] : 2 ≤ 2 * (B + 1)))
  refine ⟨ζ, ⟨hζ, (min_le_left _ _).trans (by norm_num)⟩, hsq', ?_⟩
  have hh := (le_div_iff₀ hden).mp hsq
  have hprod : B * ζ ^ 2 ≤ c₀ := by
    nlinarith only [hh, mul_nonneg hB (sq_nonneg ζ), sq_nonneg ζ]
  exact (div_le_iff₀ hc₀).mpr (by simpa only [B, one_mul] using hprod)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A uniform actual-kernel comparison on the entire microscopic stopping
window. No intermediate set, mass, transport bound, microscopic entropy or
kernel comparison is supplied by the caller. -/
theorem uniform_actual_stopping_window_kernel_power_bound
    (A F : ℝ) {c₀ lam : ℝ}
    (hc₀ : c₀ ∈ Ioc (0 : ℝ) 1) (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], Module.finrank ℝ E = 4 →
      ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
      ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) (1 / 4) →
      X.kernelStart ≤ splittingStart X.time δ 1 →
      Icc X.kernelStart X.time ⊆ X.domain.regular →
      -A ≤ X.entropy → X.almostStatic δ →
      ∀ {t ρ s : ℝ}, t ∈ Icc (-2 : ℝ) (-1) → ρ ∈ Ioc (0 : ℝ) (1 / 10) →
      t - s ∈ Icc (c₀ * ρ ^ 2) (2 * ρ ^ 2) → ∀ q : X.data.M,
      kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F →
      ∀ z : X.data.M, ρ ^ 4 * X.kernel q t z s ≤
        C * X.kernel X.data.basepoint 0 z s ^ lam := by
  obtain ⟨ζ, hζ, hζsq, hsmall⟩ := exists_stopping_window_transport_fraction hc₀.1 hlam
  let L : ℝ≥0 := ⟨2 * ζ ^ 2 / c₀, div_nonneg (by positivity) hc₀.1.le⟩
  let Y := potentialSublevelEntropyBudget A F
  let omegaMass := intermediateTransportMassConstant A F ζ
  let Cstar := kernelPowerComparisonConstant 4 lam (-1) Y 1 L L
  let C := (4 / c₀ ^ 2) * Cstar * (4 / omegaMass) ^ lam
  have homegaMass : 0 < omegaMass := intermediateTransportMassConstant_pos A F hζ.1
  have hCstar : 0 < Cstar := kernelPowerComparisonConstant_pos _ _ _ _ _ _ _
  have hC : 0 < C :=
    mul_pos (mul_pos (div_pos (by norm_num) (sq_pos_of_pos hc₀.1)) hCstar)
      (Real.rpow_pos_of_pos (div_pos (by norm_num) homegaMass) _)
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ hdim X htime δ hδ ha hJ hN hstatic t ρ s ht hρ hage q hpotential z
  let S := X.data.S
  let K := X.kernel
  let a := X.kernelStart
  let β := intermediateTransportTimeScale ζ
  let v := t - (β * ρ) ^ 2
  let u := t - (ζ * ρ) ^ 2
  have hβ : 0 < β := intermediateTransportTimeScale_pos hζ.1
  have hρ1 : ρ ≤ 1 := hρ.2.trans (by norm_num)
  have hvt : v < t := by
    dsimp only [v]
    exact sub_lt_self _ (sq_pos_of_pos (mul_pos hβ hρ.1))
  have hvages : t - v ∈ Icc ((intermediateTransportTimeScale ζ * ρ) ^ 2 / 2)
      ((intermediateTransportTimeScale ζ * ρ) ^ 2) := by
    dsimp only [v, β]
    constructor <;> nlinarith only [sq_nonneg (intermediateTransportTimeScale ζ * ρ)]
  obtain ⟨w, _, hB, _, hsub, hmass⟩ := X.exists_intermediate_transport_center_ball
    hdim A F hζ htime hδ ha hJ hN hstatic ht ⟨hρ.1, hρ1⟩ hvages q hpotential
  let B := riemannianBallOf (S.base.metric v) w (Real.sqrt (4 *
    (RicciFlow.Bamler.Variance.Hn 4 * (t - v))))
  have hK : IsEvolvingHeatKernel S.base.metric a 0 K := by
    simpa only [S, a, K, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : a ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    dsimp only [a]
    linarith only [hh, hinv]
  have hρsq : ρ ^ 2 ≤ 1 / 100 := by
    nlinarith only [hρ.1, hρ.2, mul_nonneg hρ.1.le (sub_nonneg.mpr hρ.2)]
  have hsband : s ∈ Icc (-3 : ℝ) (-1) := by
    constructor <;> linarith only [ht.1, ht.2, hage.1, hage.2, hρsq,
      mul_pos hc₀.1 (sq_pos_of_pos hρ.1)]
  have has : a ≤ s := by linarith only [ha4, hsband.1]
  have hsu : s < u := by
    dsimp only [u]
    have hh := mul_le_mul_of_nonneg_right hζsq (sq_nonneg ρ)
    nlinarith only [hage.1, hh, mul_pos hc₀.1 (sq_pos_of_pos hρ.1)]
  have huT : u ≤ t := sub_le_self _ (sq_nonneg _)
  have huvb : u ≤ v ∧ v ≤ 0 := by
    obtain ⟨_, _, huv, hvb, _⟩ := hsub (show w ∈ B from by
      change riemannianEDistOf (S.base.metric v) w w < ENNReal.ofReal _
      rw [riemannianEDistOf_self]
      have hH := RicciFlow.Bamler.Variance.Hn_pos 4
      have hdv := sub_pos.mpr hvt
      exact ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    exact ⟨huv, by simpa only [htime] using hvb⟩
  have hΔlo : c₀ / 2 * ρ ^ 2 ≤ u - s := by
    dsimp only [u]
    have hh := mul_le_mul_of_nonneg_right hζsq (sq_nonneg ρ)
    nlinarith only [hage.1, hh]
  have hΔhi : u - s ≤ 2 * ρ ^ 2 := by
    dsimp only [u]
    nlinarith only [hage.2, sq_nonneg (ζ * ρ)]
  have hΔ1 : u - s ≤ 1 := by linarith only [hΔhi, hρsq]
  have ht0 : t < 0 := by linarith only [ht.2]
  have hav : a ≤ v := (has.trans hsu.le).trans huvb.1
  let μ := conjugateKernelMeasure S.base.metric K 0 X.data.basepoint v
  let _ : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate hav huvb.2 le_rfl _
  have hmassReal : omegaMass * ρ ^ 4 ≤ μ.real B := by
    have hh := ENNReal.toReal_mono (measure_ne_top μ B) hmass
    change (ENNReal.ofReal (omegaMass * ρ ^ 4)).toReal ≤ (μ B).toReal at hh
    simpa only [ENNReal.toReal_ofReal (mul_nonneg homegaMass.le (pow_nonneg hρ.1.le _)),
      Measure.real] using hh
  have hmasspos : 0 < μ.real B := (mul_pos homegaMass (pow_pos hρ.1 _)).trans_le hmassReal
  have hscalar (x : X.data.M) : (-1 : ℝ) ≤ metricScalarAt (S.base.metric s) x := by
    have hsδ : s ∈ Icc (splittingStart X.time δ 1) (splittingEnd X.time δ 1) := by
      simp only [splittingStart, splittingEnd, htime, one_pow, mul_one, zero_sub]
      constructor <;> linarith only [hsband.1, hsband.2, hinv, hδ.2]
    have hh := hstatic.scalar_lower s hsδ x
    simp only [one_pow, inv_one, mul_one] at hh
    exact (by linarith only [hδ.2] : (-1 : ℝ) ≤ -δ).trans hh
  have hR (x : X.data.M) : -1 / (u - s) ≤ metricScalarAt (S.base.metric s) x :=
    ((div_le_iff₀ (sub_pos.mpr hsu)).mpr (by linarith only [hΔ1])).trans (hscalar x)
  have hgap (b : ℝ) (hbt : b ≤ t) : b - u ≤ L * (u - s) := by
    change b - u ≤ (2 * ζ ^ 2 / c₀) * (u - s)
    have hh := mul_le_mul_of_nonneg_left hΔlo
      (div_nonneg (by positivity) hc₀.1.le : 0 ≤ 2 * ζ ^ 2 / c₀)
    have hid : (2 * ζ ^ 2 / c₀) * (c₀ / 2 * ρ ^ 2) = (ζ * ρ) ^ 2 := by
      field_simp [hc₀.1.ne']
    rw [hid] at hh
    dsimp only [u] at *
    linarith only [hh, hbt]
  have hW (x : X.data.M) (hx : x ∈ B) :
      (riemannianWassersteinOne (S.base.metric u)
        (conjugateKernelProbability S.base.metric K hK (has.trans hsu.le) huvb.1 huvb.2 x)
        (conjugateKernelProbability S.base.metric K hK (has.trans hsu.le) huT ht0.le q)).toReal ≤
          (1 : ℝ≥0) * Real.sqrt (u - s) := by
    obtain ⟨_, _, _, _, _, hw⟩ := hsub hx
    rw [riemannianWassersteinOne_comm]
    have hroot : ζ * ρ ≤ Real.sqrt (u - s) := by
      apply Real.le_sqrt_of_sq_le
      have hh := mul_le_mul_of_nonneg_right hζsq (sq_nonneg ρ)
      nlinarith only [hh, hΔlo]
    exact hw.le.trans (by change ζ * ρ ≤ (1 : ℝ) * Real.sqrt (u - s); simpa using hroot)
  have hcut : Real.exp (-F / 4) / 2 ≤ Real.exp
      (-kernelPotential S.base.metric K t 0 X.data.basepoint q / 4) := by
    exact (div_le_self (Real.exp_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans
      (Real.exp_le_exp.mpr (by linarith only [hpotential]))
  have hagepos : 0 < t - s := (mul_pos hc₀.1 (sq_pos_of_pos hρ.1)).trans_le hage.1
  have hageSmall : t - s ≤ 1 / 10 := by linarith only [hage.2, hρsq]
  have hNq := X.entropy_lower_at_small_slicing_scale hdim A F htime hδ ha hJ hN hstatic
    ht q hcut (by norm_num : (0 : ℝ) < 1) (Real.sqrt_pos.mpr hagepos)
    (by simpa only [inv_one, one_mul, Real.sq_sqrt hagepos.le] using hageSmall)
  have hNq' : -Y ≤ pointedNashEntropy S.base.metric K s t q := by
    simpa only [inv_one, one_mul, Real.sq_sqrt hagepos.le, sub_sub_cancel] using hNq
  have hsmall' : 32 * (lam / (1 - lam)) * (kernelProfileLipschitz 4 1 (-1) : ℝ) ^ 2 * L ≤ 1 := by
    change 32 * (lam / (1 - lam)) * (kernelProfileLipschitz 4 1 (-1) : ℝ) ^ 2 *
      (2 * ζ ^ 2 / c₀) ≤ 1
    convert hsmall using 1; ring
  have hcomp := normalized_kernel_power_bound_of_transport_slice_mass hdim hlam.1 hlam.2
    (-1) Y 1 L L hsmall' S X.data.isSolution hK hg hflow hcarrier has hsu huvb.1 huT
    huvb.2 ht0.le (by linarith only [hvt, ht0] : v < 0) le_rfl X.data.basepoint q hB
    hmasspos hR (hgap v hvt.le) (hgap t le_rfl) hW hNq' z
  have hk0 : 0 ≤ K X.data.basepoint 0 z s :=
    (hK.positive s 0 has (by linarith only [hsband.2]) le_rfl _ _).le
  have hkq : 0 ≤ K q t z s := (hK.positive s t has (sub_pos.mp hagepos) ht0.le _ _).le
  have hΔsq : (u - s) ^ 2 ≤ 4 * ρ ^ 4 := by
    have hh := mul_nonneg (sub_nonneg.mpr hΔhi) (add_nonneg (by positivity : 0 ≤ 2 * ρ ^ 2)
      (sub_pos.mpr hsu).le)
    nlinarith only [hh]
  have hratio : (u - s) ^ 2 * K X.data.basepoint 0 z s / μ.real B ≤
      (4 / omegaMass) * K X.data.basepoint 0 z s := by
    apply (div_le_iff₀ hmasspos).mpr
    have hh := mul_le_mul_of_nonneg_right hmassReal
      (mul_nonneg (by positivity : 0 ≤ 4 / omegaMass) hk0)
    have hh' := mul_le_mul_of_nonneg_right hΔsq hk0
    have hid : omegaMass * ρ ^ 4 * (4 / omegaMass * K X.data.basepoint 0 z s) =
        4 * ρ ^ 4 * K X.data.basepoint 0 z s := by
      field_simp [homegaMass.ne']
    rw [hid] at hh
    exact hh'.trans (by simpa only [mul_comm] using hh)
  have hpower := Real.rpow_le_rpow (div_nonneg (mul_nonneg (sq_nonneg _) hk0) hmasspos.le)
    hratio hlam.1.le
  rw [Real.mul_rpow (by positivity : 0 ≤ 4 / omegaMass) hk0] at hpower
  have hmacro := hcomp.trans (mul_le_mul_of_nonneg_left hpower hCstar.le)
  have hlowSq : c₀ ^ 2 / 4 * ρ ^ 4 ≤ (u - s) ^ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hΔlo)
      (add_nonneg (sub_pos.mpr hsu).le
        (mul_nonneg (div_nonneg hc₀.1.le (by norm_num)) (sq_nonneg _) :
          0 ≤ c₀ / 2 * ρ ^ 2))
    nlinarith only [hh]
  have hlow := mul_le_mul_of_nonneg_right hlowSq hkq
  have hscaled := mul_le_mul_of_nonneg_left (hlow.trans hmacro)
    (by positivity : 0 ≤ 4 / c₀ ^ 2)
  convert hscaled using 1 <;> dsimp only [C, Cstar,
      K] <;> (try simp only [NNReal.coe_one]) <;> field_simp [hc₀.1.ne']


end UniformKernelPower

section UniformGaussian
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Variance RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff ENNReal NNReal

private theorem interpolate_two_positive_upper_bounds {x U V θ : ℝ}
    (hx : 0 < x) (hθ : θ ∈ Icc (0 : ℝ) 1) (hU : x ≤ U) (hV : x ≤ V) :
    x ≤ U ^ θ * V ^ (1 - θ) := by
  calc
    x = x ^ θ * x ^ (1 - θ) := by
      rw [← Real.rpow_add hx, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hx.le hU hθ.1)
      (Real.rpow_le_rpow hx.le hV (sub_nonneg.mpr hθ.2))
      (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg (hx.le.trans hU) _)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

section GaussianWindow
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem normalized_four_dimensional_gaussian_window
    (hdim : Module.finrank ℝ E = 4) {J : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s t ρ c₀ Y : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hst : s < t) (hTb : t ≤ b)
    (hcpos : 0 < c₀) (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 10))
    (hage : t - s ∈ Icc (c₀ * ρ ^ 2) (2 * ρ ^ 2)) (q : M)
    (hR : ∀ x, -1 / (t - s) ≤ metricScalarAt (S.base.metric s) x)
    (hNq' : -Y ≤ pointedNashEntropy S.base.metric K s t q)
    (w : M) (hw : IsHnCenter S.base.metric K q t s w) (z : M) :
    ρ ^ 4 * K q t z s ≤
      (gaussianKernelBound 4 (-1) 1 * Real.exp Y / c₀ ^ 2) *
        Real.exp (-(riemannianEDistOf (S.base.metric s) w z).toReal ^ 2 / (18 * ρ ^ 2)) := by
  let G := gaussianKernelBound 4 (-1) 1
  let d := t - s
  let r := (riemannianEDistOf (S.base.metric s) w z).toReal
  have hd : 0 < d := sub_pos.mpr hst
  have hρpos : 0 < ρ := hρ.1
  have hh := (kernel_gaussian_bounds S hS hK hg hflow hcarrier has hst hTb
    (by omega : 0 < Module.finrank ℝ E) (-1 / d) hR (by norm_num : (0 : ℝ) < 1) q).1 w hw z
  have hparam : (-1 / d) * (t - s) = -1 := div_mul_cancel₀ _ hd.ne'
  simp only [SolutionOn.family_metric, hdim, Nat.cast_ofNat, hparam,
    show (4 : ℝ) / 2 = 2 by norm_num,
    show (8 + 1 : ℝ) = 9 by norm_num] at hh
  rw [Real.rpow_neg (show 0 ≤ t - s from (sub_pos.mpr hst).le) (2 : ℝ),
    Real.rpow_two] at hh
  have hG : 0 < G := gaussianKernelBound_pos (by norm_num : 0 < 4) (-1) 1
  have hentropy : Real.exp (-pointedNashEntropy S.base.metric K s t q) ≤ Real.exp Y :=
    Real.exp_le_exp.mpr (by linarith only [hNq'])
  have hdsq : c₀ ^ 2 * ρ ^ 4 ≤ d ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hage.1)
      (add_nonneg hd.le (mul_nonneg hcpos.le (sq_nonneg ρ)))
    nlinarith only [hp]
  have hratio : ρ ^ 4 / d ^ 2 ≤ 1 / c₀ ^ 2 :=
    (div_le_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos hcpos)).mpr
      (by nlinarith only [hdsq])
  have hgauss : Real.exp (-r ^ 2 / (9 * d)) ≤ Real.exp (-r ^ 2 / (18 * ρ ^ 2)) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff₀ (by positivity : 0 < 9 * d)
      (by positivity : 0 < 18 * ρ ^ 2)).mpr
    exact mul_le_mul_of_nonpos_left (by linarith only [hage.2] : 9 * d ≤ 18 * ρ ^ 2)
      (neg_nonpos.mpr (sq_nonneg r))
  have hmul := mul_le_mul_of_nonneg_left hh (pow_nonneg hρ.1.le 4)
  have hnormalize : ρ ^ 4 * K q t z s ≤
      G * (ρ ^ 4 / d ^ 2) * Real.exp (-pointedNashEntropy S.base.metric K s t q) *
        Real.exp (-r ^ 2 / (9 * d)) := by
    convert hmul using 1; dsimp only [G, d, r]; ring
  have hfirst : ρ ^ 4 * K q t z s ≤
      G * (ρ ^ 4 / d ^ 2) * Real.exp Y * Real.exp (-r ^ 2 / (9 * d)) :=
    hnormalize.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hentropy (by positivity : 0 ≤ G * (ρ ^ 4 / d ^ 2)))
      (Real.exp_nonneg _))
  have hsecond := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hG.le) (Real.exp_nonneg Y))
    (Real.exp_nonneg (-r ^ 2 / (9 * d)))
  have hthird := mul_le_mul_of_nonneg_left hgauss
    (by positivity : 0 ≤ G * (1 / c₀ ^ 2) * Real.exp Y)
  convert hfirst.trans (hsecond.trans hthird) using 1; dsimp only [G, r]; ring
end GaussianWindow

private theorem actual_cutoff_stopping_gaussian_bound
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) {c₀ : ℝ} (hc₀ : c₀ ∈ Ioc (0 : ℝ) 1)
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t ρ s : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 10))
    (hage : t - s ∈ Icc (c₀ * ρ ^ 2) (2 * ρ ^ 2)) (q : X.data.M)
    (hpotential : kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F)
    (w : X.data.M) (hw : IsHnCenter X.data.S.base.metric X.kernel q t s w) (z : X.data.M) :
    ρ ^ 4 * X.kernel q t z s ≤
      (gaussianKernelBound 4 (-1) 1 * Real.exp (potentialSublevelEntropyBudget A F) / c₀ ^ 2) *
        Real.exp (-(riemannianEDistOf (X.data.S.base.metric s) w z).toReal ^ 2 / (18 * ρ ^ 2)) := by
  let S := X.data.S
  let K := X.kernel
  let a := X.kernelStart
  let Y := potentialSublevelEntropyBudget A F
  let d := t - s
  have hcpos : 0 < c₀ := hc₀.1
  have hd : 0 < d := (mul_pos hcpos (sq_pos_of_pos hρ.1)).trans_le hage.1
  have hst : s < t := sub_pos.mp hd
  have hρsq : ρ ^ 2 ≤ 1 / 100 := by
    nlinarith only [hρ.1, hρ.2, mul_nonneg hρ.1.le (sub_nonneg.mpr hρ.2)]
  have hdsmall : d ≤ 1 / 10 := by linarith only [hage.2, hρsq]
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : a ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    dsimp only [a]
    linarith only [hh, hinv]
  have hsband : s ∈ Icc (-3 : ℝ) (-1) := by
    constructor <;> linarith only [ht.1, ht.2, hd, hdsmall]
  have has : a ≤ s := by linarith only [ha4, hsband.1]
  have ht0 : t < 0 := by linarith only [ht.2]
  have hK : IsEvolvingHeatKernel S.base.metric a 0 K := by
    simpa only [S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hscalar (x : X.data.M) : (-1 : ℝ) ≤ metricScalarAt (S.base.metric s) x := by
    have hb : s ∈ Icc (splittingStart X.time δ 1) (splittingEnd X.time δ 1) := by
      simp only [splittingStart, splittingEnd, htime, one_pow, mul_one, zero_sub]
      constructor <;> linarith only [hsband.1, hsband.2, hinv, hδ.2]
    have hh := hstatic.scalar_lower s hb x
    simp only [one_pow, inv_one, mul_one] at hh
    exact (by linarith only [hδ.2] : (-1 : ℝ) ≤ -δ).trans hh
  have hR (x : X.data.M) : -1 / d ≤ metricScalarAt (S.base.metric s) x :=
    ((div_le_iff₀ hd).mpr (by linarith only [hdsmall])).trans (hscalar x)
  have hcut : Real.exp (-F / 4) / 2 ≤ Real.exp
      (-kernelPotential S.base.metric K t 0 X.data.basepoint q / 4) := by
    exact (div_le_self (Real.exp_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans
      (Real.exp_le_exp.mpr (by linarith only [hpotential]))
  have hNq := X.entropy_lower_at_small_slicing_scale hdim A F htime hδ ha hJ hN hstatic
    ht q hcut (by norm_num : (0 : ℝ) < 1) (Real.sqrt_pos.mpr hd)
    (by simpa only [inv_one, one_mul, Real.sq_sqrt hd.le] using hdsmall)
  have hNq' : -Y ≤ pointedNashEntropy S.base.metric K s t q := by
    rw [inv_one, one_mul, Real.sq_sqrt hd.le] at hNq
    have hear : t - d = s := by dsimp only [d]; ring
    rw [hear] at hNq
    exact hNq
  exact normalized_four_dimensional_gaussian_window hdim S X.data.isSolution
    hK hg hflow hcarrier has hst ht0.le hcpos hρ hage q hR hNq' w hw z

/-- Gaussian localization of the original microscopic kernel against the
original macro density to power 1-α, with constants preceding every row. -/
theorem uniform_actual_stopping_window_gaussian_localization
    (A F : ℝ) {c₀ α : ℝ}
    (hc₀ : c₀ ∈ Ioc (0 : ℝ) 1) (hα : α ∈ Ioc (0 : ℝ) (1 / 2)) :
    0 < stoppingWindowGaussianDecayRate α ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], Module.finrank ℝ E = 4 →
      ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
      ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) (1 / 4) →
      X.kernelStart ≤ splittingStart X.time δ 1 →
      Icc X.kernelStart X.time ⊆ X.domain.regular → -A ≤ X.entropy → X.almostStatic δ →
      ∀ {t ρ s : ℝ}, t ∈ Icc (-2 : ℝ) (-1) → ρ ∈ Ioc (0 : ℝ) (1 / 10) →
      t - s ∈ Icc (c₀ * ρ ^ 2) (2 * ρ ^ 2) → ∀ q : X.data.M,
      kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F →
      ∀ w : X.data.M, IsHnCenter X.data.S.base.metric X.kernel q t s w →
      ∀ z : X.data.M, ρ ^ 4 * X.kernel q t z s ≤
        C * X.kernel X.data.basepoint 0 z s ^ (1 - α) *
          Real.exp (-stoppingWindowGaussianDecayRate α *
            (riemannianEDistOf (X.data.S.base.metric s) w z).toReal ^ 2 / ρ ^ 2) := by
  let lam := 1 - α / 2
  let θ := (1 - α) / lam
  have hlam : lam ∈ Ioo (0 : ℝ) 1 := by dsimp only [lam]; constructor <;> linarith only [hα.1, hα.2]
  have hθ0 : 0 < θ := div_pos (by linarith only [hα.2]) hlam.1
  have hθ1 : θ < 1 := (div_lt_one hlam.1).mpr (by dsimp only [lam]; linarith only [hα.1])
  have hθlam : lam * θ = 1 - α := by dsimp only [θ]; field_simp [hlam.1.ne']
  have hrate : (1 - θ) / 18 = stoppingWindowGaussianDecayRate α := by
    dsimp only [stoppingWindowGaussianDecayRate]
    apply (div_eq_div_iff (by norm_num : (18 : ℝ) ≠ 0)
      (mul_ne_zero (by norm_num) hlam.1.ne')).mpr
    change (1 - θ) * (36 * lam) = α * 18
    have hleq : lam = 1 - α / 2 := rfl
    nlinarith only [hθlam, hleq]
  have hratepos : 0 < stoppingWindowGaussianDecayRate α := by
    rw [← hrate]
    exact div_pos (sub_pos.mpr hθ1) (by norm_num)
  obtain ⟨CP, hCP, hpower⟩ := uniform_actual_stopping_window_kernel_power_bound.{u, uE} A F hc₀ hlam
  let CG := gaussianKernelBound 4 (-1) 1 * Real.exp (potentialSublevelEntropyBudget A F) / c₀ ^ 2
  have hCG : 0 < CG := div_pos (mul_pos
    (gaussianKernelBound_pos (by norm_num : 0 < 4) (-1) 1) (Real.exp_pos _))
    (sq_pos_of_pos hc₀.1)
  let C := CP ^ θ * CG ^ (1 - θ)
  refine ⟨hratepos, C, mul_pos (Real.rpow_pos_of_pos hCP _) (Real.rpow_pos_of_pos hCG _), ?_⟩
  intro E _ _ _ hdim X htime δ hδ ha hJ hN hstatic t ρ s ht hρ hage q hpotential w hw z
  have hp := hpower E hdim X htime hδ ha hJ hN hstatic ht hρ hage q hpotential z
  have hg := actual_cutoff_stopping_gaussian_bound hdim A F hc₀ X htime hδ ha hJ hN hstatic
    ht hρ hage q hpotential w hw z
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hρsq : ρ ^ 2 ≤ 1 / 100 := by
    nlinarith only [hρ.1, hρ.2, mul_nonneg hρ.1.le (sub_nonneg.mpr hρ.2)]
  have hsbound : -3 ≤ s := by linarith only [ht.1, hage.2, hρsq]
  have has : X.kernelStart ≤ s := by linarith only [ha4, hsbound]
  have hst : s < t := by nlinarith only [hage.1, mul_pos hc₀.1 (sq_pos_of_pos hρ.1)]
  have htT : t ≤ X.time := by rw [htime]; linarith only [ht.2]
  have hx : 0 < ρ ^ 4 * X.kernel q t z s := mul_pos (pow_pos hρ.1 _)
    (X.isKernel.positive s t has hst htT q z)
  have hk0 : 0 < X.kernel X.data.basepoint 0 z s := by
    have hh := X.isKernel.positive s X.time has (hst.trans_le htT) le_rfl X.data.basepoint z
    simpa only [htime] using hh
  have hi := interpolate_two_positive_upper_bounds hx ⟨hθ0.le, hθ1.le⟩ hp hg
  rw [Real.mul_rpow hCP.le (Real.rpow_nonneg hk0.le _),
    ← Real.rpow_mul hk0.le, hθlam,
    Real.mul_rpow hCG.le (Real.exp_nonneg _), ← Real.exp_mul] at hi
  have hexponent : (-(riemannianEDistOf (X.data.S.base.metric s) w z).toReal ^ 2 /
      (18 * ρ ^ 2)) * (1 - θ) = -stoppingWindowGaussianDecayRate α *
        (riemannianEDistOf (X.data.S.base.metric s) w z).toReal ^ 2 / ρ ^ 2 := by
    rw [← hrate]
    ring
  rw [hexponent] at hi
  convert hi using 1; dsimp only [C]; ring

end UniformGaussian

section UniformTail
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Transport RicciFlow.Bamler.Variance

/-- The original stopping-window kernel has an exponentially small tail at
every exterior point of the actual admitted P-star neighborhood. The same
constant precedes the row, microscopic radius and outer factor L. -/
theorem uniform_actual_stopping_window_gaussian_tail
    (A F : ℝ) {c₀ α : ℝ}
    (hc₀ : c₀ ∈ Ioc (0 : ℝ) 1) (hα : α ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], Module.finrank ℝ E = 4 →
      ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
      ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) (1 / 4) →
      X.kernelStart ≤ splittingStart X.time δ 1 →
      Icc X.kernelStart X.time ⊆ X.domain.regular → -A ≤ X.entropy → X.almostStatic δ →
      ∀ {t ρ s : ℝ} (_ht : t ∈ Icc (-2 : ℝ) (-1))
        (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 10)),
      t - s ∈ Icc (c₀ * ρ ^ 2) (2 * ρ ^ 2) → ∀ q : X.data.M,
      kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F →
      ∀ (L : ℝ) (hL : 2 * Real.sqrt (2 * Hn 4) + 2 ≤ L),
      X.kernelStart ≤ t - (L * ρ) ^ 2 →
      ∀ w : X.data.M, IsHnCenter X.data.S.base.metric X.kernel q t s w →
      ∀ z : X.data.M, (z, s) ∉ kernelParabolicNeighborhood X.isKernel (q, t)
        ⟨L * ρ, mul_nonneg (by linarith only [hL, Real.sqrt_nonneg (2 * Hn 4)]) hρ.1.le⟩
        ⟨(L * ρ) ^ 2, sq_nonneg _⟩ ⟨(L * ρ) ^ 2, sq_nonneg _⟩ →
      ρ ^ 4 * X.kernel q t z s ≤
        C * X.kernel X.data.basepoint 0 z s ^ (1 - α) *
          Real.exp (-α * L ^ 2 / (144 * (1 - α / 2))) := by
  obtain ⟨hrate, C, hC, hgaussian⟩ :=
    uniform_actual_stopping_window_gaussian_localization.{u, uE} A F hc₀ hα
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ hdim X htime δ hδ ha hJ hN hstatic t ρ s ht hρ hage q hpotential L hL href w hw z
    hout
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hρsq : ρ ^ 2 ≤ 1 / 100 := by
    nlinarith only [hρ.1, hρ.2, mul_nonneg hρ.1.le (sub_nonneg.mpr hρ.2)]
  have has : X.kernelStart ≤ s := by linarith only [ha4, ht.1, hage.2, hρsq]
  have hst : s < t := by nlinarith only [hage.1, mul_pos hc₀.1 (sq_pos_of_pos hρ.1)]
  have htb : t ≤ X.time := by rw [htime]; linarith only [ht.2]
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hSR : ∀ r ∈ Ioo X.kernelStart X.time,
      ∀ (x : X.data.M) (v : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (X.data.S.base.metric r) x v v ≤
        deriv (fun u => (X.data.S.base.metric u).inner x v v) r := by
    intro r hr x v
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨r, hJ (Ioo_subset_Icc_self hr)⟩ x v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hdimL : 2 * Real.sqrt (2 * Hn (Module.finrank ℝ E)) + 2 ≤ L := by
    simpa only [hdim] using hL
  have hdist := distance_center_ge_half_radius_of_not_mem_kernelParabolicNeighborhood
    X.isKernel hg hSR hρ.1 hdimL has hst htb hage.2 href q w z hw hout
  let d := (riemannianEDistOf (X.data.S.base.metric s) w z).toReal
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hL0 : 0 ≤ L := by linarith only [hL, Real.sqrt_nonneg (2 * Hn 4)]
  have hsq := (sq_le_sq₀ (div_nonneg (mul_nonneg hL0 hρ.1.le) (by norm_num)) hd0).mpr hdist
  have hratio : L ^ 2 / 4 ≤ d ^ 2 / ρ ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hρ.1)).mpr
    nlinarith only [hsq]
  have hexp : Real.exp (-stoppingWindowGaussianDecayRate α * d ^ 2 / ρ ^ 2) ≤
      Real.exp (-α * L ^ 2 / (144 * (1 - α / 2))) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonpos_left hratio (neg_nonpos.mpr hrate.le)
    calc
      _ = -stoppingWindowGaussianDecayRate α * (d ^ 2 / ρ ^ 2) := by ring
      _ ≤ -stoppingWindowGaussianDecayRate α * (L ^ 2 / 4) := hh
      _ = _ := by
        have hn : (1 - α / 2) ≠ 0 := ne_of_gt (by linarith only [hα.2])
        dsimp only [stoppingWindowGaussianDecayRate]
        field_simp [hn]
        ring
  have hk0 : 0 ≤ X.kernel X.data.basepoint 0 z s := by
    have hh := (X.isKernel.positive s X.time has (hst.trans_le htb) le_rfl X.data.basepoint z).le
    simpa only [htime] using hh
  exact (hgaussian E hdim X htime hδ ha hJ hN hstatic ht hρ hage q hpotential w hw z).trans
    (mul_le_mul_of_nonneg_left hexp (mul_nonneg hC.le (Real.rpow_nonneg hk0 _)))

end UniformTail

section UniformDomination
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open RicciFlow.Bamler.Transport RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal NNReal

/-- The annulus charge domination with its constant preceding the model
space `E`. -/
theorem uniform_annulus_charge_domination (A F : ℝ) {σ α : ℝ}
    (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2)) (hα : α ∈ Ioc (0 : ℝ) (1 / 30720)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], Module.finrank ℝ E = 4 →
      ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
      ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) (1 / 512) →
      X.kernelStart ≤ splittingStart X.time δ 1 →
      Icc X.kernelStart X.time ⊆ X.domain.regular → -A ≤ X.entropy → X.almostStatic δ →
      ∀ (y : Fin 2 → ℝ → X.data.M → ℝ),
      IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
      ∀ {t ρ : ℝ}, t ∈ Icc (-2 : ℝ) (-1) → ∀ (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 10)),
      ∀ q : X.data.M,
      kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F →
      ∀ (L₀ : ℝ) (hL₀ : 2 * Real.sqrt (2 * Hn 4) + 2 ≤ L₀) (N : ℕ),
      X.kernelStart ≤ t - (2 ^ N * L₀ * ρ) ^ 2 → ∀ {β : ℝ}, 0 < β →
      ρ ^ 4 * (∫ s in (t - ρ ^ 2)..(t - σ * ρ ^ 2), ∫ x,
          twoCoordinateSlicingCharge X.data.S.base.metric y β s x
            ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s) ≤
        C * (∑ j ∈ Finset.range N, annulusGaussianWeight α L₀ j *
            (X.slicingChargeMeasure y α β (kernelParabolicBall X.isKernel (q, t)
              ⟨2 ^ j * L₀ * ρ, mul_nonneg (mul_nonneg (pow_nonneg zero_le_two j)
                (by linarith only [hL₀, Real.sqrt_nonneg (2 * Hn 4)])) hρ.1.le⟩)).toReal +
          annulusGaussianWeight α L₀ N * (X.slicingChargeMeasure y α β univ).toReal) := by
  have hα2 : α ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hα.1, by linarith only [hα.2]⟩
  have hc₀ : σ ∈ Ioc (0 : ℝ) 1 := ⟨hσ.1, by linarith only [hσ.2]⟩
  obtain ⟨hrate, C₁, hC₁, hloc⟩ :=
    uniform_actual_stopping_window_gaussian_localization.{u, uE} A F hc₀ hα2
  obtain ⟨C₂, hC₂, htail⟩ := uniform_actual_stopping_window_gaussian_tail.{u, uE} A F hc₀ hα2
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = (C₁ + C₂) * (16 * Real.pi) ^ (2 * α) := ⟨_, rfl⟩
  have hC : 0 < C := by
    rw [hCdef]
    exact mul_pos (by linarith only [hC₁, hC₂])
      (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ hdim X htime δ hδ ha hJ hN hstatic y hy t ρ ht hρ q hpot L₀ hL₀ N hstart β hβ
  have hL0 : 0 ≤ L₀ := by linarith only [hL₀, Real.sqrt_nonneg (2 * Hn 4)]
  let P : ℕ → Set (X.data.M × ℝ) := fun j => kernelParabolicBall X.isKernel (q, t)
    ⟨2 ^ j * L₀ * ρ, mul_nonneg (mul_nonneg (pow_nonneg zero_le_two j) hL0) hρ.1.le⟩
  have hP (j : ℕ) : MeasurableSet (P j) := measurableSet_kernelParabolicBall X.isKernel _ _
  have hfin := X.original_slicing_charge_measure_finite_and_le hdim A htime hδ ha hJ hN
    hstatic y hy ⟨hα.1.le, hα.2⟩ hβ
  have := hfin.1
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hb := annulusGaussianWeight_nonneg α L₀
  -- time bookkeeping
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha8 : X.kernelStart ≤ -8 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hρsq : ρ ^ 2 ≤ 1 / 100 := by
    nlinarith only [hρ.1, hρ.2, mul_nonneg hρ.1.le (sub_nonneg.mpr hρ.2)]
  have hρsq0 : 0 < ρ ^ 2 := sq_pos_of_pos hρ.1
  have hσρ : σ * ρ ^ 2 ≤ ρ ^ 2 := by nlinarith only [hρsq0, hσ.2]
  have hσρ0 : 0 < σ * ρ ^ 2 := mul_pos hσ.1 hρsq0
  have hle : t - ρ ^ 2 ≤ t - σ * ρ ^ 2 := by linarith only [hσρ]
  have hWband (s : ℝ) (hs : s ∈ Icc (t - ρ ^ 2) (t - σ * ρ ^ 2)) :
      s ∈ Icc (-3 : ℝ) (-1) :=
    ⟨by linarith only [hs.1, ht.1, hρsq], by linarith only [hs.2, ht.2, hσρ0]⟩
  have hWage (s : ℝ) (hs : s ∈ Icc (t - ρ ^ 2) (t - σ * ρ ^ 2)) :
      t - s ∈ Icc (σ * ρ ^ 2) (2 * ρ ^ 2) :=
    ⟨by linarith only [hs.2], by linarith only [hs.1, hρsq0]⟩
  have htb : t ≤ X.time := by rw [htime]; linarith only [ht.2]
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hSR : ∀ r ∈ Ioo X.kernelStart X.time,
      ∀ (x : X.data.M) (v : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (X.data.S.base.metric r) x v v ≤
        deriv (fun u => (X.data.S.base.metric u).inner x v v) r := by
    intro r hr x v
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨r, hJ (Ioo_subset_Icc_self hr)⟩ x v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  -- pointwise kernel domination on the window
  have hpt (s : ℝ) (hs : s ∈ Icc (t - ρ ^ 2) (t - σ * ρ ^ 2)) (x : X.data.M) :
      ρ ^ 4 * X.kernel q t x s ≤
        C * (X.kernel X.data.basepoint 0 x s * Real.exp (α * kernelPotential
          X.data.S.base.metric X.kernel s 0 X.data.basepoint x)) *
        (∑ j ∈ Finset.range N, annulusGaussianWeight α L₀ j * (P j).indicator 1 (x, s) +
          annulusGaussianWeight α L₀ N) := by
    have hage := hWage s hs
    have hs3 := hWband s hs
    have has : X.kernelStart ≤ s := by linarith only [ha8, hs3.1]
    have hst : s < t := by linarith only [hage.1, hσρ0]
    obtain ⟨w, hw⟩ := X.isKernel.exists_isHnCenter hg hSR has hst.le htb q
    have hK0 : 0 ≤ X.kernel X.data.basepoint 0 x s := by
      have hh := (X.isKernel.positive s X.time has (hst.trans_le htb) le_rfl
        X.data.basepoint x).le
      simpa only [htime] using hh
    have hk0 : 0 ≤ X.kernel X.data.basepoint 0 x s ^ (1 - α) := Real.rpow_nonneg hK0 _
    have hweight := X.kernel_rpow_one_sub_le_weighted hdim htime
      ⟨hα.1.le, by linarith only [hα.2]⟩ has
      ⟨by linarith only [hs3.1], by linarith only [hs3.2]⟩ x
    have hS0 : 0 ≤ ∑ j ∈ Finset.range N, annulusGaussianWeight α L₀ j *
        (P j).indicator 1 (x, s) + annulusGaussianWeight α L₀ N :=
      add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hb j)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (hb N)
    have hδ4 : δ ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hδ.1, by linarith only [hδ.2]⟩
    calc ρ ^ 4 * X.kernel q t x s ≤ ((C₁ + C₂) * X.kernel X.data.basepoint 0 x s ^ (1 - α)) *
          (∑ j ∈ Finset.range N, annulusGaussianWeight α L₀ j * (P j).indicator 1 (x, s) +
            annulusGaussianWeight α L₀ N) := by
          apply le_mul_weighted_indicator_sum N _ hb P (x, s)
            (mul_nonneg (by linarith only [hC₁, hC₂]) hk0)
          · intro _
            have h1 := hloc E hdim X htime hδ4 ha hJ hN hstatic ht hρ hage q hpot w hw x
            have he : Real.exp (-stoppingWindowGaussianDecayRate α *
                (riemannianEDistOf (X.data.S.base.metric s) w x).toReal ^ 2 / ρ ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) (sq_nonneg _))
                (sq_nonneg _))
            have hA := mul_le_mul_of_nonneg_left he (mul_nonneg hC₁.le hk0)
            have hB := mul_nonneg hC₂.le hk0
            rw [show annulusGaussianWeight α L₀ 0 = 1 from rfl]
            linarith only [h1, hA, hB]
          · intro j hj hz
            have hpow : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
            have hL : 2 * Real.sqrt (2 * Hn 4) + 2 ≤ 2 ^ j * L₀ :=
              hL₀.trans (le_mul_of_one_le_left hL0 hpow)
            have hpowN : (2 : ℝ) ^ j ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hj.le
            have hrad : (2 ^ j * L₀ * ρ) ^ 2 ≤ (2 ^ N * L₀ * ρ) ^ 2 := by
              have h0 : 0 ≤ 2 ^ j * L₀ * ρ :=
                mul_nonneg (mul_nonneg (by positivity) hL0) hρ.1.le
              have h1 : 2 ^ j * L₀ * ρ ≤ 2 ^ N * L₀ * ρ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpowN hL0) hρ.1.le
              exact pow_le_pow_left₀ h0 h1 2
            have hst2 : X.kernelStart ≤ t - (2 ^ j * L₀ * ρ) ^ 2 := by
              linarith only [hstart, hrad]
            have h2 := htail E hdim X htime hδ4 ha hJ hN hstatic ht hρ hage q hpot (2 ^ j * L₀) hL
              hst2 w hw x (by
                intro hmem
                apply hz
                exact mem_kernelParabolicBall_of_mem_neighborhood X.isKernel _ _ _ hmem)
            have hB := mul_nonneg (mul_nonneg hC₁.le hk0) (Real.exp_pos
              (-α * (2 ^ j * L₀) ^ 2 / (144 * (1 - α / 2)))).le
            rw [show annulusGaussianWeight α L₀ (j + 1) =
              Real.exp (-α * (2 ^ j * L₀) ^ 2 / (144 * (1 - α / 2))) from rfl]
            linarith only [h2, hB]
      _ = ((C₁ + C₂) * (∑ j ∈ Finset.range N, annulusGaussianWeight α L₀ j *
            (P j).indicator 1 (x, s) + annulusGaussianWeight α L₀ N)) *
            X.kernel X.data.basepoint 0 x s ^ (1 - α) := by ring
      _ ≤ ((C₁ + C₂) * (∑ j ∈ Finset.range N, annulusGaussianWeight α L₀ j *
            (P j).indicator 1 (x, s) + annulusGaussianWeight α L₀ N)) *
            ((16 * Real.pi) ^ (2 * α) * (X.kernel X.data.basepoint 0 x s *
              Real.exp (α * kernelPotential X.data.S.base.metric X.kernel s 0
                X.data.basepoint x))) :=
          mul_le_mul_of_nonneg_left hweight (mul_nonneg (by linarith only [hC₁, hC₂]) hS0)
      _ = _ := by rw [hCdef]; ring
  -- the original charge measure, its density and Tonelli
  have hK0 : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
    simpa only [htime] using X.isKernel
  have hJ' : Icc X.kernelStart 0 ⊆ X.domain.regular := by simpa only [htime] using hJ
  have hg0 := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hDtime : Icc (-4 : ℝ) (-1 / 2) ⊆ Icc X.kernelStart 0 := fun s hs =>
    ⟨by linarith only [ha8, hs.1], by linarith only [hs.2]⟩
  have hbefore : Icc (-4 : ℝ) (-1 / 2) ⊆ Ico X.kernelStart 0 := fun s hs =>
    ⟨(hDtime hs).1, by linarith only [hs.2]⟩
  have hsub : Icc (-4 : ℝ) (-1 / 2) ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro s hs
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hs.1, hs.2, hinv, hδ.2]
  have hys (i : Fin 2) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hQc := X.data.isSolution.twoCoordinateSlicingCharge_continuousOn y
    (hDtime.trans hJ') hys hβ
  have hfc := (kernelPotential_contMDiffOn_earlier hK0 le_rfl X.data.basepoint).continuousOn.mono
    (prod_mono hbefore Subset.rfl)
  have hχc : ContinuousOn (fun z : ℝ × X.data.M => macroJacobianTimeCutoff z.1)
      (Icc (-4 : ℝ) (-1 / 2) ×ˢ univ) :=
    (macroJacobianTimeCutoff_contDiff.continuous.comp continuous_fst).continuousOn
  have hFc : ContinuousOn (Function.uncurry fun s x => macroJacobianTimeCutoff s *
      twoCoordinateSlicingCharge X.data.S.base.metric y β s x *
      Real.exp (α * kernelPotential X.data.S.base.metric X.kernel s 0 X.data.basepoint x))
      (Icc (-4 : ℝ) (-1 / 2) ×ˢ univ) :=
    ((hχc.mul hQc).mul (Real.continuous_exp.comp_continuousOn (hfc.const_mul α))).congr
      (fun _ _ => rfl)
  have hQ0 := (X.original_slicing_charge_integrable_and_le hdim A htime hδ ha hJ hN
    hstatic y hy ⟨hα.1.le, hα.2⟩ hβ).1
  let H : X.data.M × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (C *
    (∑ j ∈ Finset.range N, annulusGaussianWeight α L₀ j * (P j).indicator 1 z +
      annulusGaussianWeight α L₀ N))
  have hHm : Measurable H :=
    (measurable_const.mul ((Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (measurable_one.indicator (hP j))).add
        measurable_const)).ennreal_ofReal
  have hrep := hK0.lintegral_conjugateSpacetimeChargeMeasure hg0
    (by linarith only [ha8] : X.kernelStart < -4) (by norm_num : (-1 / 2 : ℝ) < 0)
    X.data.basepoint _ hFc H hHm
  -- the weighted ball masses
  have hlin : ∫⁻ z, H z ∂X.slicingChargeMeasure y α β ≤ ENNReal.ofReal C *
      (∑ j ∈ Finset.range N, ENNReal.ofReal (annulusGaussianWeight α L₀ j) *
        X.slicingChargeMeasure y α β (P j) +
        ENNReal.ofReal (annulusGaussianWeight α L₀ N) * X.slicingChargeMeasure y α β univ) := by
    refine le_of_le_of_eq (lintegral_le_weighted_ball_masses (N := N) (X.slicingChargeMeasure y α β)
      H 1 measurable_one P hP (fun j => ENNReal.ofReal (annulusGaussianWeight α L₀ j))
      (ENNReal.ofReal (annulusGaussianWeight α L₀ N)) (ENNReal.ofReal C) fun z => ?hdom) ?heq
    case heq => simp only [withDensity_one]
    case hdom =>
      have hterm (j : ℕ) : ENNReal.ofReal (annulusGaussianWeight α L₀ j * (P j).indicator 1 z) =
          ENNReal.ofReal (annulusGaussianWeight α L₀ j) * (P j).indicator 1 z := by
        by_cases hz : z ∈ P j <;> simp [hz]
      apply le_of_eq
      simp only [H, Pi.one_apply, mul_one]
      have hj0 : ∀ j ∈ Finset.range N,
          0 ≤ annulusGaussianWeight α L₀ j * (P j).indicator 1 z := fun j _ =>
        mul_nonneg (hb j) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (Finset.sum_nonneg hj0) (hb N),
        ENNReal.ofReal_sum_of_nonneg hj0]
      simp only [hterm]
  -- the pole-kernel window integral against the weighted macro charge
  have hmain : ENNReal.ofReal (ρ ^ 4 * ∫ s in (t - ρ ^ 2)..(t - σ * ρ ^ 2), ∫ x,
      twoCoordinateSlicingCharge X.data.S.base.metric y β s x
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s) ≤
      ∫⁻ z, H z ∂X.slicingChargeMeasure y α β := by
    rw [ENNReal.ofReal_mul (by positivity), intervalIntegral.integral_of_le hle]
    calc _ ≤ ENNReal.ofReal (ρ ^ 4) * ∫⁻ s in Ioc (t - ρ ^ 2) (t - σ * ρ ^ 2),
            ∫⁻ x, ENNReal.ofReal (twoCoordinateSlicingCharge X.data.S.base.metric y β s x)
              ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s := by
          gcongr
          exact (ofReal_integral_le_lintegral_ofReal _ _).trans
            (lintegral_mono fun s => ofReal_integral_le_lintegral_ofReal _ _)
      _ = ∫⁻ s in Ioc (t - ρ ^ 2) (t - σ * ρ ^ 2), ENNReal.ofReal (ρ ^ 4) *
            ∫⁻ x, ENNReal.ofReal (twoCoordinateSlicingCharge X.data.S.base.metric y β s x)
              ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ s in Icc (t - ρ ^ 2) (t - σ * ρ ^ 2), ENNReal.ofReal (ρ ^ 4) *
            ∫⁻ x, ENNReal.ofReal (twoCoordinateSlicingCharge X.data.S.base.metric y β s x)
              ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s :=
          lintegral_mono_set Ioc_subset_Icc_self
      _ ≤ ∫⁻ s in Icc (t - ρ ^ 2) (t - σ * ρ ^ 2), ∫⁻ x, ENNReal.ofReal
            ((macroJacobianTimeCutoff s * twoCoordinateSlicingCharge X.data.S.base.metric y β s x *
              Real.exp (α * kernelPotential X.data.S.base.metric X.kernel s 0
                X.data.basepoint x)) * X.kernel X.data.basepoint 0 x s) * H (x, s)
              ∂sliceVolume X.data.S.base.metric s := by
          refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun s hs => ?_)
          have hs3 := hWband s hs
          have has : X.kernelStart ≤ s := by linarith only [ha8, hs3.1]
          have hst : s < t := by linarith only [(hWage s hs).1, hσρ0]
          have hKc : Measurable (fun x => ENNReal.ofReal (X.kernel q t x s)) :=
            ((X.isKernel.smooth.contMDiff_spatial has hst htb).continuous.comp
              (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            conjugateKernelMeasure_of_lt _ _ hst]
          refine (lintegral_withDensity_le_lintegral_mul _ hKc _).trans
            (lintegral_mono fun x => ?_)
          have hQx := hQ0 s ⟨by linarith only [hs3.1], by linarith only [hs3.2]⟩ x
          have hKq : 0 ≤ X.kernel q t x s := (X.isKernel.positive s t has hst htb q x).le
          have hK0x : 0 ≤ X.kernel X.data.basepoint 0 x s := by
            have hh := (X.isKernel.positive s X.time has (hst.trans_le htb) le_rfl
              X.data.basepoint x).le
            simpa only [htime] using hh
          have hχ := macroJacobianTimeCutoff_eq_one hs3
          simp only [Pi.mul_apply, H]
          rw [← ENNReal.ofReal_mul (p := ρ ^ 4) (by positivity), ← ENNReal.ofReal_mul hKq,
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg
              (macroJacobianTimeCutoff_mem_Icc s).1 hQx) (Real.exp_pos _).le) hK0x)]
          apply ENNReal.ofReal_le_ofReal
          rw [hχ]
          calc X.kernel q t x s * (ρ ^ 4 * twoCoordinateSlicingCharge X.data.S.base.metric y β s x)
              = (ρ ^ 4 * X.kernel q t x s) *
                  twoCoordinateSlicingCharge X.data.S.base.metric y β s x := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hpt s hs x) hQx
            _ = _ := by ring
      _ ≤ ∫⁻ s in Icc (-4 : ℝ) (-1 / 2), ∫⁻ x, ENNReal.ofReal
            ((macroJacobianTimeCutoff s * twoCoordinateSlicingCharge X.data.S.base.metric y β s x *
              Real.exp (α * kernelPotential X.data.S.base.metric X.kernel s 0
                X.data.basepoint x)) * X.kernel X.data.basepoint 0 x s) * H (x, s)
              ∂sliceVolume X.data.S.base.metric s :=
          lintegral_mono_set fun s hs =>
            ⟨by linarith only [(hWband s hs).1], by linarith only [(hWband s hs).2]⟩
      _ = _ := hrep.symm
  -- back to real numbers
  have hterm_ne (j : ℕ) : ENNReal.ofReal (annulusGaussianWeight α L₀ j) *
      X.slicingChargeMeasure y α β (P j) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hsum_ne := ENNReal.sum_ne_top.mpr fun j (_ : j ∈ Finset.range N) => hterm_ne j
  have htail_ne : ENNReal.ofReal (annulusGaussianWeight α L₀ N) *
      X.slicingChargeMeasure y α β univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hR := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C))
    (ENNReal.add_ne_top.mpr ⟨hsum_ne, htail_ne⟩)
  refine ((ENNReal.ofReal_le_iff_le_toReal hR).mp (hmain.trans hlin)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, ENNReal.toReal_add hsum_ne htail_ne,
    ENNReal.toReal_sum fun j _ => hterm_ne j]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hb _)]
  rfl

end UniformDomination

/-- The branch determinant growth with `η₁` preceding the model space `E`. -/
theorem uniform_endpoint_branch_det_growth :
    ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 / 10 ∧ ∀ η : ℝ, 0 < η → η ≤ η₁ →
    ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
    ∀ {δ : ℝ}, 0 < δ → δ ≤ η / 32 → δ ≤ 1 / 512 →
    X.kernelStart ≤ splittingStart X.time δ 1 →
    Icc X.kernelStart X.time ⊆ X.domain.regular →
    ∀ (y : Fin 2 → ℝ → X.data.M → ℝ),
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    ∀ {t : ℝ}, t ∈ Icc (-2 : ℝ) (-1) → ∀ q : X.data.M,
    ∀ {ρ R : ℝ}, 0 < ρ → ρ ≤ R → R ≤ 1 →
    ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
    IsPositiveLowerGramNormalizer (averagedSplittingGram X.data.S.base.metric X.kernel t η ρ q
      (poleShiftedCoordinates y t q)) A →
    IsPositiveLowerGramNormalizer (averagedSplittingGram X.data.S.base.metric X.kernel t η R q
      (poleShiftedCoordinates y t q)) B →
    (∀ r ∈ Icc ρ R, ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram X.data.S.base.metric X.kernel t η r q
        (poleShiftedCoordinates y t q)) Q ∧
      IsStrongSplittingMap X.data.S.base.metric X.kernel t η r q
        (splittingLinearAction Q (poleShiftedCoordinates y t q))) →
    A.det ≤ (4 : ℝ) ^ η * (R / ρ) ^ (2 * η) * B.det := by
  obtain ⟨η₁, hη₁, hη₁10, hgrowth⟩ :=
    positiveLowerSplittingGramNormalizer_relative_growth_of_strong_branch.{uE, uE, u} 2
  refine ⟨η₁, hη₁, hη₁10, ?_⟩
  intro η hη hηη₁ E _ _ _ X htime δ hδ hδη hδ512 ha hJ y hy t ht q ρ R hρ hρR hR1 A B hA hB hbranch
  let g := X.data.S.base.metric
  have hK : IsEvolvingHeatKernel g X.kernelStart X.time X.kernel := X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hinv : 32 * η⁻¹ ≤ δ⁻¹ := by
    have h := inv_anti₀ hδ hδη
    rwa [inv_div, div_eq_mul_inv] at h
  have hu : 10 ≤ η⁻¹ := by
    have h := inv_anti₀ hη (hηη₁.trans hη₁10)
    norm_num at h
    exact h
  have ha' : X.kernelStart ≤ -δ⁻¹ := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    exact hh
  have h4 : (η / 4)⁻¹ = 4 * η⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hstart : X.kernelStart ≤ splittingStart t (η / 4) 1 := by
    simp only [splittingStart, one_pow, mul_one, h4]
    linarith only [ha', hinv, hu, ht.1]
  have hT : t ≤ X.time := by rw [htime]; linarith only [ht.2]
  have hsmooth : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (poleShiftedCoordinates y t q i))
      (Icc (splittingStart t (η / 4) 1) t ×ˢ univ) := by
    intro i
    have hsub : Icc (splittingStart t (η / 4) 1) t ⊆
        Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
      intro s hs
      simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, h4, mem_Icc] at hs ⊢
      constructor
      · linarith only [hs.1, hinv, hu, ht.1]
      · linarith only [hs.2, ht.2, hδ512]
    exact ((hy.smooth i).mono (prod_mono hsub Subset.rfl)).sub
      (contMDiffOn_const (c := y i t q))
  have hmain := hgrowth η hη hηη₁ (η / 4) (by positivity) le_rfl E E X.data.M 𝓘(ℝ, E) g X.kernel
    X.kernelStart X.time t 1 hK hg hstart hT one_pos q 2 le_rfl (poleShiftedCoordinates y t q)
    hsmooth ρ R hρ hρR hR1 A B hA hB hbranch
  exact det_le_of_strong_branch_growth hA hB hρ hρR hη.le hmain.1

/-- At a retained pole, the stopping cost on `[t - ρ², t - σρ²]` exceeds the
pole-kernel integral of the regularized charge by at most `2β`. -/
theorem ClosedUnitRicciSource.stopping_cost_le_pole_charge_add
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0) {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512)) (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {t ρ σ β : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 10))
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hβ : 0 < β) (q : X.data.M) :
    twoCoordinateStoppingCost X.data.S.base.metric X.kernel y t q (t - ρ ^ 2) (t - σ * ρ ^ 2) ≤
      (∫ s in (t - ρ ^ 2)..(t - σ * ρ ^ 2), ∫ x,
        twoCoordinateSlicingCharge X.data.S.base.metric y β s x
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s) + 2 * β := by
  let g := X.data.S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  let D := Icc (-4 : ℝ) (-1 / 2)
  let s0 := t - ρ ^ 2
  let d0 := t - σ * ρ ^ 2
  have hr2 : 0 < ρ ^ 2 := pow_pos hρ.1 2
  have hrmax2 : ρ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := (sq_le_sq₀ hρ.1.le (by norm_num)).2 hρ.2
  have hsd : s0 < d0 := by
    have hh := mul_lt_mul_of_pos_right hσ.2 hr2
    dsimp only [s0, d0]
    simp only [one_mul] at hh
    exact sub_lt_sub_left hh t
  have hdt : d0 < t := sub_lt_self t (mul_pos hσ.1 hr2)
  have hs3 : -3 ≤ s0 := by dsimp only [s0]; nlinarith only [ht.1, hrmax2]
  have hd1 : d0 ≤ -1 := by
    have hh := mul_nonneg hσ.1.le (sq_nonneg ρ)
    dsimp only [d0]
    linarith only [ht.2, hh]
  have hwin : Icc s0 d0 ⊆ D := fun v hv =>
    ⟨by linarith only [hs3, hv.1], by linarith only [hd1, hv.2]⟩
  have hK : IsEvolvingHeatKernel g a 0 K := by simpa only [g, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha8 : a ≤ -8 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    change a ≤ _ at hh
    linarith only [hh, hinv]
  have hDtime : D ⊆ Icc a 0 := fun v hv =>
    ⟨by linarith only [ha8, hv.1], by linarith only [hv.2]⟩
  have hDsplit : D ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hv.1, hv.2, hinv, hδ.2]
  have hys (i : Fin 2) := (hy.smooth i).mono (prod_mono hDsplit Subset.rfl)
  have hJD := hDtime.trans hJ'
  have has : a ≤ s0 := by linarith only [ha8, hs3]
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  exact X.data.isSolution.stopping_cost_le_slicing_charge_add_two_mul y hJD hys
    hK hg has hsd hdt ht0 hDtime hwin hβ q

/-- A positive lower normalizer of order two has positive determinant. -/
theorem det_pos_of_isPositiveLowerGramNormalizer {G B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsPositiveLowerGramNormalizer G B) : 0 < B.det := by
  have hlow : B 0 1 = 0 := hB.1 (by decide)
  rw [Matrix.det_fin_two, hlow, zero_mul, sub_zero]
  exact mul_pos (hB.2.1 0) (hB.2.1 1)

theorem chargedRadiusAtStopStatement : ChargedRadiusAtStopStatement.{u, uE} := by
  obtain ⟨η₀, hη₀, -, hgrowth⟩ := uniform_endpoint_branch_det_growth.{u, uE}
  have hlag := pstarBoxLag_ge
  have hlagpos : 0 < pstarBoxLag := by linarith only [hlag]
  refine ⟨min η₀ (min (1 / 24) (25 / (2 * pstarBoxLag))), by positivity, ?_⟩
  intro η hη A F σ α hσ hα
  have hηη₀ : η ≤ η₀ := hη.2.trans (min_le_left _ _)
  have hη24 : η ≤ 1 / 24 := hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηlag : η ≤ 25 / (2 * pstarBoxLag) :=
    hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη1 : η < 1 := by linarith only [hη24]
  have hση : 0 < σ * (1 - η) := mul_pos hσ.1 (by linarith only [hη1])
  obtain ⟨C, hC, hdom⟩ := uniform_annulus_charge_domination.{u, uE} A F hσ hα
  obtain ⟨L₀, hL₀def⟩ : ∃ L : ℝ, L = 2 * Real.sqrt (2 * Hn 4) + 2 := ⟨_, rfl⟩
  have hL₀ : 2 * Real.sqrt (2 * Hn 4) + 2 ≤ L₀ := hL₀def.ge
  have hL₀1 : 1 ≤ L₀ := by linarith only [hL₀, Real.sqrt_nonneg (2 * Hn 4)]
  have hL₀18 : L₀ ≤ 18 := by
    have hHn : 2 * Hn 4 ≤ 64 := by
      have := Real.pi_lt_four
      have := Real.pi_pos
      simp only [Hn]
      norm_num
      nlinarith
    have hs : Real.sqrt (2 * Hn 4) ≤ 8 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith only [hHn]
    linarith only [hL₀def, hs]
  obtain ⟨κ, hκdef⟩ : ∃ k : ℝ, k = α / (144 * (1 - α / 2)) := ⟨_, rfl⟩
  have hκ : 0 < κ := by
    rw [hκdef]
    exact div_pos hα.1 (by linarith only [hα.2])
  obtain ⟨S, hS, hSsum⟩ := exists_dyadicGaussianWeight_sum_bound (p := 4 + 2 * η) hκ hL₀1
  obtain ⟨Dphys, hDdef⟩ : ∃ D : ℝ, D = 1 / (2 * pstarBoxLag) := ⟨_, rfl⟩
  have hD : 0 < Dphys := by rw [hDdef]; positivity
  have hDlag : pstarBoxLag * Dphys = 1 / 2 := by rw [hDdef]; field_simp
  have hD200 : Dphys ≤ 1 / 200 := by nlinarith only [hDlag, hlag, hD]
  obtain ⟨Λ, hΛ, hΛb⟩ :=
    exists_exp_neg_div_sq_le_rpow (κ := κ * Dphys ^ 2 / 100) (by positivity) (4 + 2 * η)
  obtain ⟨Cb, hCbdef⟩ : ∃ c : ℝ, c = pstarCoordinateBoxConstant A F := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c' : ℝ, c' = σ * (1 - η) / (16 * C * S) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  have hE0 : 0 < Real.exp (κ * L₀ ^ 2) := Real.exp_pos _
  obtain ⟨mstar, hmdef⟩ : ∃ m : ℝ, m = σ * (1 - η) / (3200 * C * Real.exp (κ * L₀ ^ 2) * Λ) :=
    ⟨_, rfl⟩
  have hmstar : 0 < mstar := by rw [hmdef]; positivity
  refine ⟨(200 * Cb ^ 2 / 5 ^ 4 * (4 : ℝ) ^ η * 5 ^ (4 + 2 * η) / c).toNNReal,
    (Dphys / 5).toNNReal, Real.toNNReal_pos.mpr (by positivity),
    mstar, hmstar, ?_⟩
  intro E _ _ _ hdim X htime δ hδ hδη ha hJ hN hstatic y hy t ρ β ht hρ hβ q hq
  dsimp only
  intro hcost Aρ hAρ hdiag hnorm hM1 hM2 hbranch hβsmall hmass
  -- the stop: saturation, determinant and the cost comparison
  have hρ0 : 0 < ρ := hρ.1
  have hρ1 : ρ ≤ 1 := hρ.2.trans (by norm_num)
  have hlow : Aρ 0 1 = 0 := hAρ.1 (by decide)
  obtain ⟨hdA, hsat⟩ := stopping_cost_ge_of_transformed_prefix_lower Aρ hσ.1 hρ0
    ⟨hη.1.le, hη1⟩ hlow (hAρ.2.1 0) (hdiag 1).le hcost hM1 hM2
  have hdet100 := det_lt_of_opNorm_lt_of_lowerTriangular hAρ.1 hAρ.2.1 hρ0 hnorm
  have hcostI := X.stopping_cost_le_pole_charge_add htime hδ ha hJ y hy ht hρ
    ⟨hσ.1, by linarith only [hσ.2]⟩ hβ q
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = ρ ^ (2 * η) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; exact Real.rpow_pos_of_pos hρ0 _
  have hdAr : Aρ.det * r < 100 := by
    rw [Real.rpow_neg hρ0.le, ← hrdef] at hdet100
    have := mul_lt_mul_of_pos_right hdet100 hr
    rwa [mul_assoc, inv_mul_cancel₀ hr.ne', mul_one] at this
  have hinvdA : r / 100 ≤ 1 / Aρ.det := by
    rw [div_le_div_iff₀ (by norm_num) hdA]
    linarith only [hdAr]
  have hβ' : 2 * β ≤ σ * (1 - η) / (8 * Aρ.det) := by
    rw [← hrdef] at hβsmall
    have h1 : σ * (1 - η) / (8 * Aρ.det) = σ * (1 - η) / 8 * (1 / Aρ.det) := by
      field_simp
    have h2 : σ * (1 - η) * r / 800 = σ * (1 - η) / 8 * (r / 100) := by ring
    rw [h1]
    rw [h2] at hβsmall
    exact hβsmall.trans (mul_le_mul_of_nonneg_left hinvdA (by positivity))
  -- time bookkeeping
  have hinv : 512 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have hks : X.kernelStart ≤ -512 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  -- the dyadic depth
  obtain ⟨N, hNsmall, hNw⟩ := exists_dyadic_depth (κ := κ) (L₀ := L₀) hκ.le
    (by linarith only [hL₀1]) hρ0 hD
  have hNrad : 2 ^ N * L₀ * ρ ≤ 18 := by
    cases N with
    | zero =>
      simp only [pow_zero, one_mul]
      nlinarith only [hL₀18, hρ.2, hρ0, hL₀1]
    | succ n =>
      have h := hNsmall n (Nat.lt_succ_self n)
      have : 2 ^ (n + 1) * L₀ * ρ = 2 * (2 ^ n * L₀ * ρ) := by ring
      linarith only [h, this, hD200]
  have hstartN : X.kernelStart ≤ t - (2 ^ N * L₀ * ρ) ^ 2 := by
    have h0 : 0 ≤ 2 ^ N * L₀ * ρ := by positivity
    nlinarith only [hks, ht.1, hNrad, h0]
  have hdomN := hdom E hdim X htime hδ ha hJ hN hstatic y hy ht hρ q hq L₀ hL₀ N hstartN hβ
  -- weights, masses and the share
  have hRnn (j : ℕ) : 0 ≤ 2 ^ j * L₀ * ρ := by positivity
  let m : ℕ → ℝ := fun j => (X.slicingChargeMeasure y α β
    (kernelParabolicBall X.isKernel (q, t) ⟨2 ^ j * L₀ * ρ, hRnn j⟩)).toReal
  let w : ℕ → ℝ := fun j => (2 ^ j * L₀) ^ (4 + 2 * η) / S
  let U := (X.slicingChargeMeasure y α β univ).toReal
  have hU0 : 0 ≤ U := ENNReal.toReal_nonneg
  have hbridge (j : ℕ) : annulusGaussianWeight α L₀ j = dyadicGaussianWeight κ L₀ j := by
    rw [hκdef]; exact annulusGaussianWeight_eq_dyadicGaussianWeight α L₀ j
  have hb : ∀ j ∈ Finset.range N, 0 ≤ annulusGaussianWeight α L₀ j :=
    fun j _ => annulusGaussianWeight_nonneg α L₀ j
  have hw : ∑ j ∈ Finset.range N, annulusGaussianWeight α L₀ j * w j ≤ 1 := by
    have heq : ∑ j ∈ Finset.range N, annulusGaussianWeight α L₀ j * w j =
        (∑ j ∈ Finset.range N, dyadicGaussianWeight κ L₀ j * (2 ^ j * L₀) ^ (4 + 2 * η)) / S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hbridge j]
      simp only [w]
      ring
    rw [heq, div_le_one hS]
    exact hSsum N
  have htail : C * (annulusGaussianWeight α L₀ N * U) ≤
      ρ ^ 4 * (σ * (1 - η) / (8 * Aρ.det)) / 2 := by
    have hbN : annulusGaussianWeight α L₀ N ≤ Real.exp (κ * L₀ ^ 2) * (Λ * (ρ ^ 4 * r)) := by
      rw [hbridge N]
      refine hNw.trans (mul_le_mul_of_nonneg_left ?_ hE0.le)
      have he : -κ * Dphys ^ 2 / (100 * ρ ^ 2) = -(κ * Dphys ^ 2 / 100) / ρ ^ 2 := by
        field_simp
      have hp : ρ ^ (4 + 2 * η) = ρ ^ 4 * r := by
        rw [Real.rpow_add hρ0, hrdef]
        norm_cast
      rw [he, ← hp]
      exact hΛb ρ hρ0 hρ1
    have hb0 := annulusGaussianWeight_nonneg α L₀ N
    have hUm : U ≤ mstar := hmass
    have h1 : C * (annulusGaussianWeight α L₀ N * U) ≤
        C * ((Real.exp (κ * L₀ ^ 2) * (Λ * (ρ ^ 4 * r))) * mstar) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hbN hUm hU0 (by positivity)) hC.le
    have h2 : C * ((Real.exp (κ * L₀ ^ 2) * (Λ * (ρ ^ 4 * r))) * mstar) =
        ρ ^ 4 * (σ * (1 - η)) * r / 3200 := by
      rw [hmdef]
      field_simp
    have h3 : ρ ^ 4 * (σ * (1 - η)) * r / 3200 ≤ ρ ^ 4 * (σ * (1 - η) / (8 * Aρ.det)) / 2 := by
      have e : ρ ^ 4 * (σ * (1 - η) / (8 * Aρ.det)) / 2 =
          ρ ^ 4 * (σ * (1 - η)) / 16 * (1 / Aρ.det) := by
        field_simp
        ring
      have e2 : ρ ^ 4 * (σ * (1 - η)) * r / 3200 = ρ ^ 4 * (σ * (1 - η)) / 16 * (r / 200) := by
        ring
      rw [e, e2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [hinvdA, hr]
    linarith only [h1, h2, h3]
  obtain ⟨j, hj, hshare⟩ := exists_charged_dyadic_share (N := N)
    (annulusGaussianWeight α L₀) w m hb hw hσ.1 hη1 hρ0 hdA hC hsat hcostI hβ' hdomN htail
  -- the charged radius
  have hjN : j < N := Finset.mem_range.mp hj
  have h5R : 5 * (2 ^ j * L₀ * ρ) ≤ Dphys := hNsmall j hjN
  let R : ℝ≥0 := ⟨2 ^ j * L₀ * ρ, hRnn j⟩
  have hRc : (R : ℝ) = 2 ^ j * L₀ * ρ := rfl
  have hRpos : 0 < (R : ℝ) := by rw [hRc]; positivity
  have hρ5R : ρ ≤ 5 * (R : ℝ) := by
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    rw [hRc]
    nlinarith only [h2j, hL₀1, hρ0, mul_le_mul_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le h2j hL₀1) hρ0.le]
  have h5R1 : 5 * (R : ℝ) ≤ 1 := by rw [hRc]; linarith only [h5R, hD200]
  have hRatio : (R : ℝ) / ρ = 2 ^ j * L₀ := by rw [hRc]; field_simp
  -- the charged ball has positive mass
  have hwj : 0 < w j := by simp only [w]; positivity
  have hshare0 : 0 < ρ ^ 4 * (σ * (1 - η) / (8 * Aρ.det)) / (2 * C) * w j := by positivity
  have hmj : 0 < m j := hshare0.trans_le hshare
  have hfin := (X.original_slicing_charge_measure_finite_and_le hdim A htime hδ ha hJ hN
    hstatic y hy ⟨hα.1.le, hα.2⟩ hβ).1
  have hball_ne : X.slicingChargeMeasure y α β (kernelParabolicBall X.isKernel (q, t) R) ≠ ⊤ :=
    measure_ne_top _ _
  have hballpos : 0 < X.slicingChargeMeasure y α β (kernelParabolicBall X.isKernel (q, t) R) :=
    (ENNReal.toReal_pos_iff.mp hmj).1
  -- the branch normalizer at `5R` and the projected box
  obtain ⟨B, hB, hBs⟩ := hbranch (5 * (R : ℝ)) ⟨hρ5R, h5R1⟩
  have hdB := det_pos_of_isPositiveLowerGramNormalizer hB
  have hgr := hgrowth η hη.1 hηη₀ E X htime hδ.1 hδη hδ.2 ha hJ y hy ht q hρ0 hρ5R h5R1 Aρ B
    hAρ hB (fun r' hr' => hbranch r' ⟨hr'.1, hr'.2.trans h5R1⟩)
  have hq' : Real.exp (-F / 4) / 2 ≤ Real.exp
      (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4) := by
    have h1 : Real.exp (-F / 4) ≤ Real.exp
        (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4) :=
      Real.exp_le_exp.mpr (by linarith only [hq])
    linarith only [h1, Real.exp_pos (-F / 4)]
  have hage : pstarBoxLag * (R : ℝ) ^ 2 ≤ 1 / 10 := by
    have hR1 : pstarBoxLag * (R : ℝ) ≤ 1 / 2 := by
      rw [← hDlag]
      exact mul_le_mul_of_nonneg_left (by linarith only [h5R, hRpos, hRc]) hlagpos.le
    have hR2 : (R : ℝ) ≤ 1 / 5 := by linarith only [h5R1]
    nlinarith only [hR1, hR2, hRpos, hlagpos]
  have hbox := X.volume_projected_pstar_ball_le_of_branch hdim A F htime hδ hδη ha hJ hN
    hstatic y hy ht q hq' (NNReal.coe_pos.mp hRpos) hage hη.1 hηlag B hB hBs
  rw [← hCbdef] at hbox
  set V := (volume.prod (volume.prod volume))
      ((fun w : X.data.M × ℝ => (w.2, y 0 w.2 w.1, y 1 w.2 w.1)) ''
        kernelParabolicBall X.isKernel (q, t) (5 * R)) with hVdef
  have hVfin : V ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbox
  have hVr : V.toReal ≤ 200 * Cb ^ 2 / 5 ^ 4 * (5 * (R : ℝ)) ^ 4 / B.det := by
    have h := ENNReal.toReal_le_of_le_ofReal (by positivity) hbox
    have e : 200 * Cb ^ 2 * (R : ℝ) ^ 4 / B.det =
        200 * Cb ^ 2 / 5 ^ 4 * (5 * (R : ℝ)) ^ 4 / B.det := by
      ring
    rwa [e] at h
  have hmassj : c * ρ ^ 4 * ((R : ℝ) / ρ) ^ (4 + 2 * η) / Aρ.det ≤ m j := by
    refine le_trans (le_of_eq ?_) hshare
    rw [hRatio, hcdef]
    simp only [w]
    field_simp
    ring
  have hfinal := projected_box_le_const_mul_charge_real (by positivity) (by positivity) hc hρ0
    hRpos hdB hdA hVr hgr hmassj
  refine ⟨R, NNReal.coe_pos.mp hRpos, ?_, ?_, ?_, hballpos, ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    linarith only [h5R, hRc]
  · rw [htime]; linarith only [ht.2]
  · push_cast
    nlinarith only [hks, ht.1, h5R1, hRpos]
  · have hmj' : ENNReal.ofReal (m j) =
        X.slicingChargeMeasure y α β (kernelParabolicBall X.isKernel (q, t) R) :=
      ENNReal.ofReal_toReal hball_ne
    calc V = ENNReal.ofReal V.toReal := (ENNReal.ofReal_toReal hVfin).symm
      _ ≤ ENNReal.ofReal (200 * Cb ^ 2 / 5 ^ 4 * 4 ^ η * 5 ^ (4 + 2 * η) / c * m j) :=
        ENNReal.ofReal_le_ofReal hfinal
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), hmj']
        rfl

end RicciFlow.Bamler.Structure
