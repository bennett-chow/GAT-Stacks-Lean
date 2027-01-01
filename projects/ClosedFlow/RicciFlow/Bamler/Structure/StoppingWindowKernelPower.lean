/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.IntermediateTransportSliceMass
import RicciFlow.Bamler.Structure.TransportMassKernelPowerComparison
import RicciFlow.Bamler.Structure.SmallSlicingScaleEntropy

/-! # Actual stopping-window kernel comparison without a mass supplier

The genuine intermediate center ball supplies both its original macro mass
and its transport cost. Native two-microscopic-pole comparison, averaged
against the SAME original kernel's reproduction law, then bounds the
microscopic kernel by a power of the original macroscopic kernel. Constants
precede the source and stopping radius. This is the quantitative input to the
bad-image charge argument following `Cl_splitting_x_pp` in Bamler III,
arXiv:2009.03243v2; it does not prove the projected bad-image estimate.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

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
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- A uniform actual-kernel comparison on the entire microscopic stopping
window. No intermediate set, mass, transport bound, microscopic entropy or
kernel comparison is supplied by the caller. -/
theorem exists_actual_stopping_window_kernel_power_bound
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) {c₀ lam : ℝ}
    (hc₀ : c₀ ∈ Ioc (0 : ℝ) 1) (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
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
  intro X htime δ hδ ha hJ hN hstatic t ρ s ht hρ hage q hpotential z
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

end RicciFlow.Bamler.Structure
