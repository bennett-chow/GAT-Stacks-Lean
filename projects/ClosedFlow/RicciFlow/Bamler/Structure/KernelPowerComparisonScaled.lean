/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.KernelProfileScaling
import RicciFlow.Bamler.Structure.CenterGaussianScaled
import RicciFlow.Bamler.Structure.KernelComparisonCoefficient
import RicciFlow.Bamler.Structure.SharpKernelComparisonCoefficient
import RicciFlow.Bamler.Variance.CenterComparison
import RicciFlow.Bamler.Entropy.NashCenterTerminal
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.MeasureTheory.Integral.GaussianComparison

/-!
# Kernel power comparison at arbitrary time scale

The dimensionally normalized kernels of the original Ricci flow satisfy the
same bound as at unit scale. This is the kernel inequality underlying
Bamler III `Prop_inheriting_bounds`, before restoring the potential weights.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Shared original-kernel profile assembly from actual local entropy weights. -/
private theorem normalized_kernel_power_comparison_of_weight_bounds
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (R B U : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (l / (1 - l)) *
      (kernelProfileLipschitz (Module.finrank ℝ E) 1 R : ℝ) ^ 2 * L1 ≤ 1)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s r t₀ t₁ : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
    (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M)
    (hR : ∀ y, R / (r - s) ≤ metricScalarAt (S.family.metric s) y)
    (hL0 : t₀ - r ≤ L0 * (r - s)) (hL1 : t₁ - r ≤ L1 * (r - s))
    (hW : (riemannianWassersteinOne (S.family.metric r)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsr.le) ht₀ ht₀b x₀)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsr.le) ht₁ ht₁b x₁)).toReal
        ≤ D * Real.sqrt (r - s))
    (hweights : ∀ z₀ z₁ : M,
      IsHnCenter S.family.metric K x₀ t₀ r z₀ →
      IsHnCenter S.family.metric K x₁ t₁ r z₁ →
      (∀ p ∈ riemannianClosedBallOf (S.family.metric r) z₀
        (Real.sqrt (2 * (Hn (Module.finrank ℝ E) * (t₀ - r)))),
        pointedNashEntropy S.family.metric K s r p ≤ U) ∧
      (∀ p, -pointedNashEntropy S.family.metric K s r p ≤
        B + (Real.sqrt ((Module.finrank ℝ E : ℝ) / 2 - R) / Real.sqrt (r - s)) *
          (riemannianEDistOf (S.family.metric r) p z₁).toReal)) (y : M) :
    (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x₁ t₁ y s ≤
      ((Real.exp (B + l * U) * centerGaussianConstant (Module.finrank ℝ E) l
        (kernelProfileLipschitz (Module.finrank ℝ E) 1 R)
        (Real.sqrt (2 * (Hn (Module.finrank ℝ E) * L0)) +
          Real.sqrt (Hn (Module.finrank ℝ E) * L0) + D +
          Real.sqrt (Hn (Module.finrank ℝ E) * L1))
        (Real.sqrt ((Module.finrank ℝ E : ℝ) / 2 - R)) / (1 / 2 : ℝ) ^ l) *
          Real.exp ((1 - l) * kernelProfileLogFactor (Module.finrank ℝ E) 1 R)) *
        ((r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x₀ t₀ y s) ^ l := by
  let n := Module.finrank ℝ E
  let c := kernelProfileLipschitz n 1 R
  let A := Real.sqrt ((n : ℝ) / 2 - R)
  let d := Real.sqrt (2 * (Hn n * L0)) + Real.sqrt (Hn n * L0) + D +
    Real.sqrt (Hn n * L1)
  let B0 := kernelProfileLogFactor n 1 R
  let ρ := Real.sqrt (r - s)
  have hΔ : 0 < r - s := sub_pos.mpr hsr
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hΔ
  have hρsq : ρ ^ 2 = r - s := Real.sq_sqrt hΔ.le
  have hc : 0 < c := kernelProfileLipschitz_pos n (by norm_num) R
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let C0 := centerGaussianConstant n l c d A
  have hC0 : 0 < C0 := centerGaussianConstant_pos _ _ _ _ _
  let C1 := Real.exp (B + l * U) * C0 / (1 / 2 : ℝ) ^ l
  let C := C1 * Real.exp ((1 - l) * B0)
  let g := S.family.metric
  have har : a ≤ r := has.trans hsr.le
  have hrb : r ≤ b := ht₀.trans ht₀b
  have hSR : ∀ q ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (g q) x v v ≤ deriv (fun u ↦ (g u).inner x v v) q := by
    intro q hq x v
    have h := metricDerivAt S hS ⟨q, hflow hq⟩ x v v
    change HasDerivAt _ (-2 * metricRicciAt (g q) x (vec2 v v)) q at h
    simpa only [metricRicciAt_apply_eq_ricciTensor] using h.deriv.ge
  obtain ⟨z₀, hz₀⟩ := hK.exists_isHnCenter hg hSR har ht₀ ht₀b x₀
  obtain ⟨z₁, hz₁⟩ := hK.exists_isHnCenter hg hSR har ht₁ ht₁b x₁
  let : PseudoMetricSpace M := (g r).toPseudoMetricSpace
  let μ := conjugateKernelMeasure g K t₀ x₀ r
  let ν := conjugateKernelMeasure g K t₁ x₁ r
  let := hK.isProbabilityMeasure_conjugate har ht₀ ht₀b x₀
  let := hK.isProbabilityMeasure_conjugate har ht₁ ht₁b x₁
  let N := pointedNashEntropy g K s r
  let Q := riemannianClosedBallOf (g r) z₀ (Real.sqrt (2 * (Hn n * (t₀ - r))))
  have hroot (k : ℝ) (hk : 0 ≤ k) (t : ℝ) (L : ℝ≥0) (ht : t - r ≤ L * (r - s)) :
      Real.sqrt (k * (t - r)) ≤ Real.sqrt (k * L) * ρ := by
    calc
      _ ≤ Real.sqrt (k * (L * (r - s))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht hk)
      _ = _ := by rw [← mul_assoc, Real.sqrt_mul (by positivity)]
  have hroot0 := hroot (Hn n) (Hn_pos n).le t₀ L0 hL0
  have hroot1 := hroot (Hn n) (Hn_pos n).le t₁ L1 hL1
  have hdist : dist z₀ z₁ ≤
      (Real.sqrt (Hn n * L0) + D + Real.sqrt (Hn n * L1)) * ρ := by
    have h := hz₀.dist_le_wassersteinOne_add hK har ht₀b ht₁b hz₁
    calc
      _ ≤ _ := h.trans (add_le_add (add_le_add hroot0 hW) hroot1)
      _ = _ := by ring
  have hQdist (p : M) (hp : p ∈ Q) : dist p z₁ ≤ d * ρ := by
    have hp' : dist p z₀ ≤ Real.sqrt (2 * (Hn n * (t₀ - r))) := by
      have he : edist z₀ p ≤ ENNReal.ofReal (Real.sqrt (2 * (Hn n * (t₀ - r)))) := hp
      have hh := (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
        (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
      simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_comm z₀ p] using hh
    have hh := hroot (2 * Hn n) (mul_nonneg (by norm_num) (Hn_pos n).le) t₀ L0 hL0
    rw [mul_assoc, mul_assoc] at hh
    have hb := (dist_triangle p z₀ z₁).trans (add_le_add (hp'.trans hh) hdist)
    dsimp [d]
    nlinarith only [hb]
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hNc : Continuous N := (pointedNashEntropy_contMDiff hK has hsr hrb).continuous
  obtain ⟨hNupper, hNlower⟩ := hweights z₀ z₁ hz₀ hz₁
  obtain ⟨w, hwSmooth, hw1, hwLip, hprofile⟩ := normalized_kernel_eq_gaussian_profile
    S hS hK hg hflow hcarrier has hsr hrb hn R hR y
  have hμ : Integrable (fun p ↦ Real.exp (-(w p) ^ 2 - N p)) μ :=
    ((hwSmooth.continuous.pow 2).neg.sub hNc).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsmall' : 32 * (l / (1 - l)) * (c : ℝ) ^ 2 * (t₁ - r) ≤ ρ ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hL1
      (by dsimp [c]; positivity : 0 ≤ 32 * (l / (1 - l)) * (c : ℝ) ^ 2)
    have hb := mul_le_mul_of_nonneg_right hsmall hΔ.le
    rw [hρsq]
    nlinarith only [hh, hb]
  have hcomp := integral_gaussian_profile_power_comparison_of_upper_bound hl0.le
    (by norm_num : (0 : ℝ) < 1 / 2) hC0.le hwSmooth.continuous hNc hNupper hNlower
    (hz₀.half_le_closedBall hK har ht₀b) hμ
    (fun p hp ↦ integral_exp_sq_le_at_center_scaled_bound hl0 hl1 c hc hd hA hρ
      g K hK hg har ht₁b
      (fun q hq ↦ hSR q ⟨har.trans_lt hq.1, hq.2.trans_le ht₁b⟩)
      hsmall' x₁ z₁ p hz₁ w hwLip (fun q ↦ zero_le_one.trans (hw1 q)) (hQdist p hp))
  have hrep (x : M) (t : ℝ) (ht : r ≤ t) (htb : t ≤ b) :
      (r - s) ^ ((n : ℝ) / 2) * K x t y s = Real.exp B0 *
        ∫ p, Real.exp (-(w p) ^ 2 - N p) ∂conjugateKernelMeasure g K t x r := by
    have he := hK.classicalCore.evolution_fixed_pole has hsr ht htb y x
    rw [hK.kernelEvolution_eq_integral har ht htb] at he
    rw [← he]
    calc
      _ = ∫ p, (r - s) ^ ((n : ℝ) / 2) * K p r y s
          ∂conjugateKernelMeasure g K t x r := (integral_const_mul _ _).symm
      _ = ∫ p, Real.exp B0 * Real.exp (-(w p) ^ 2 - N p)
          ∂conjugateKernelMeasure g K t x r :=
        integral_congr_ae (Filter.Eventually.of_forall hprofile)
      _ = _ := integral_const_mul _ _
  rw [hrep x₁ t₁ ht₁ ht₁b, hrep x₀ t₀ ht₀ ht₀b]
  have hI0 : 0 ≤ ∫ p, Real.exp (-(w p) ^ 2 - N p) ∂μ :=
    integral_nonneg (fun _ ↦ (Real.exp_pos _).le)
  have hh := mul_le_mul_of_nonneg_left hcomp.2 (Real.exp_pos B0).le
  change Real.exp B0 * (∫ p, Real.exp (-(w p) ^ 2 - N p) ∂ν) ≤
    C * (Real.exp B0 * (∫ p, Real.exp (-(w p) ^ 2 - N p) ∂μ)) ^ l
  apply hh.trans_eq
  rw [Real.mul_rpow (Real.exp_pos _).le hI0, ← Real.exp_mul]
  have hexp : Real.exp ((1 - l) * B0) * Real.exp (B0 * l) = Real.exp B0 := by
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp only [C]
  calc
    _ = C1 * (Real.exp B0 * (∫ p, Real.exp (-(w p) ^ 2 - N p) ∂μ) ^ l) := by ring
    _ = C1 * ((Real.exp ((1 - l) * B0) * Real.exp (B0 * l)) *
        (∫ p, Real.exp (-(w p) ^ 2 - N p) ∂μ) ^ l) := by rw [hexp]
    _ = _ := by ring


/-- At arbitrary earlier reference `s` and comparison time `r`, the
dimensionally normalized kernels obey the unit-scale power estimate with
exactly the same explicit coefficient. The entropy lower bound is at the
second pole and the original reference `s`. -/
theorem normalized_kernel_power_comparison_bound
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (R Y : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (l / (1 - l)) *
      (kernelProfileLipschitz (Module.finrank ℝ E) 1 R : ℝ) ^ 2 * L1 ≤ 1)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s r t₀ t₁ : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
    (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M)
    (hR : ∀ y, R / (r - s) ≤ metricScalarAt (S.family.metric s) y)
    (hL0 : t₀ - r ≤ L0 * (r - s)) (hL1 : t₁ - r ≤ L1 * (r - s))
    (hW : (riemannianWassersteinOne (S.family.metric r)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsr.le) ht₀ ht₀b x₀)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsr.le) ht₁ ht₁b x₁)).toReal
        ≤ D * Real.sqrt (r - s))
    (hN1 : -Y ≤ pointedNashEntropy S.family.metric K s t₁ x₁) (y : M) :
    (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x₁ t₁ y s ≤
      kernelPowerComparisonConstant (Module.finrank ℝ E) l R Y D L0 L1 *
        ((r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x₀ t₀ y s) ^ l := by
  let n := Module.finrank ℝ E
  let A := Real.sqrt ((n : ℝ) / 2 - R)
  let ρ := Real.sqrt (r - s)
  have hΔ : 0 < r - s := sub_pos.mpr hsr
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hΔ
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hrb : r ≤ b := ht₀.trans ht₀b
  have hN0 (p : M) : pointedNashEntropy S.family.metric K s r p ≤ 0 := by
    have h := pointedNashEntropy_nonpos S hS hK hg hrb
      (fun q hq ↦ hflow ⟨hq.1, hq.2.trans_le hrb⟩)
      (fun q hq ↦ hcarrier ⟨hq.1, hq.2.trans hrb⟩)
      (show r - s ∈ Ioc 0 (r - a) from ⟨hΔ, by linarith only [has]⟩) p
    simpa only [sub_sub_cancel] using h
  have hb := normalized_kernel_power_comparison_of_weight_bounds hl0 hl1 R
    (Y + A * Real.sqrt (Hn n * L1)) 0 D L0 L1 hsmall S hS hK hg hflow hcarrier
    has hsr ht₀ ht₁ ht₀b ht₁b x₀ x₁ hR hL0 hL1 hW (fun _ z₁ _ hz₁ => by
      refine ⟨fun p _ ↦ hN0 p, fun p ↦ ?_⟩
      let : PseudoMetricSpace M := (S.family.metric r).toPseudoMetricSpace
      have h := pointedNashEntropy_sub_le_of_isHnCenter S hS hK hg hflow hcarrier
        has hsr ht₁ ht₁b hn (R / (r - s)) hR hz₁ p
      rw [sqrt_nash_coefficient_scaling _ hΔ] at h
      have hroot : Real.sqrt (Hn n * (t₁ - r)) ≤ Real.sqrt (Hn n * L1) * ρ := by
        calc
          _ ≤ Real.sqrt (Hn n * (L1 * (r - s))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL1 (Hn_pos n).le)
          _ = _ := by
            rw [← mul_assoc, Real.sqrt_mul (mul_nonneg (Hn_pos n).le L1.coe_nonneg)]
      have hmul := mul_le_mul_of_nonneg_left hroot
        (div_nonneg (Real.sqrt_nonneg ((n : ℝ) / 2 - R)) hρ.le)
      have he : (A / ρ) * (Real.sqrt (Hn n * L1) * ρ) =
          A * Real.sqrt (Hn n * L1) := by field_simp
      rw [he] at hmul
      change pointedNashEntropy S.family.metric K s t₁ x₁ -
        pointedNashEntropy S.family.metric K s r p ≤
          (A / ρ) * (Real.sqrt (Hn n * (t₁ - r)) + dist z₁ p) at h
      change -pointedNashEntropy S.family.metric K s r p ≤
        Y + A * Real.sqrt (Hn n * L1) + (A / ρ) * dist p z₁
      rw [dist_comm z₁ p] at h
      nlinarith only [h, hN1, hmul]) y
  simpa only [kernelPowerComparisonConstant, mul_zero, add_zero] using hb

/-- The arbitrary-scale normalized comparison requires a common-reference
entropy lower bound at either pole. The transfer has the same dimensionless
loss as in the unit-scale estimate. -/
theorem normalized_kernel_power_comparison_bound_of_entropy_or
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (R Y : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (l / (1 - l)) *
      (kernelProfileLipschitz (Module.finrank ℝ E) 1 R : ℝ) ^ 2 * L1 ≤ 1)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s r t₀ t₁ : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
    (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M)
    (hR : ∀ y, R / (r - s) ≤ metricScalarAt (S.family.metric s) y)
    (hL0 : t₀ - r ≤ L0 * (r - s)) (hL1 : t₁ - r ≤ L1 * (r - s))
    (hW : (riemannianWassersteinOne (S.family.metric r)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsr.le) ht₀ ht₀b x₀)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsr.le) ht₁ ht₁b x₁)).toReal
        ≤ D * Real.sqrt (r - s))
    (hN : -Y ≤ pointedNashEntropy S.family.metric K s t₀ x₀ ∨
      -Y ≤ pointedNashEntropy S.family.metric K s t₁ x₁) (y : M) :
    (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x₁ t₁ y s ≤
      kernelPowerComparisonOrConstant (Module.finrank ℝ E) l R Y D L0 L1 *
        ((r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x₀ t₀ y s) ^ l := by
  let A := Real.sqrt ((Module.finrank ℝ E : ℝ) / 2 - R)
  let B := A * D + (Module.finrank ℝ E : ℝ) / 2 * Real.log (1 + L1)
  have hB : 0 ≤ B := by
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) D.coe_nonneg)
      (mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right L1.coe_nonneg)))
  apply normalized_kernel_power_comparison_bound hl0 hl1 R (Y + B) D L0 L1 hsmall
    S hS hK hg hflow hcarrier has hsr ht₀ ht₁ ht₀b ht₁b x₀ x₁ hR hL0 hL1 hW _ y
  rcases hN with hN | hN
  · have hΔ : 0 < r - s := sub_pos.mpr hsr
    have hρ : 0 < Real.sqrt (r - s) := Real.sqrt_pos.mpr hΔ
    have h := pointedNashEntropy_comparison S hS hK hg hflow hcarrier
      has hsr ht₀ ht₁ ht₀b ht₁b (Nat.pos_of_ne_zero (NeZero.ne _))
      (R / (r - s)) hR x₀ x₁
    rw [sqrt_nash_coefficient_scaling _ hΔ] at h
    have hlog : Real.log ((t₁ - s) / (r - s)) ≤ Real.log (1 + L1) :=
      Real.log_le_log (div_pos (sub_pos.mpr (hsr.trans_le ht₁)) hΔ)
        ((div_le_iff₀ hΔ).mpr (by nlinarith only [hL1]))
    have hW' := mul_le_mul_of_nonneg_left hW
      (div_nonneg (Real.sqrt_nonneg ((Module.finrank ℝ E : ℝ) / 2 - R)) hρ.le)
    have he : (A / Real.sqrt (r - s)) * (D * Real.sqrt (r - s)) = A * D := by
      field_simp
    rw [he] at hW'
    have hbound := add_le_add hW' (mul_le_mul_of_nonneg_left hlog
      (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) / 2))
    have hh : pointedNashEntropy S.family.metric K s t₀ x₀ -
        pointedNashEntropy S.family.metric K s t₁ x₁ ≤ B := h.trans hbound
    linarith only [hh, hN]
  · linarith only [hN, hB]

/-- Original normalized kernels with the exact first-pole negative Nash factor.
The coefficient is independent of entropy, and both terminal gaps may vanish. -/
theorem normalized_kernel_power_comparison_sharp_bound
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (R : ℝ) (D L0 L1 : ℝ≥0)
    (hsmall : 32 * (l / (1 - l)) *
      (kernelProfileLipschitz (Module.finrank ℝ E) 1 R : ℝ) ^ 2 * L1 ≤ 1)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s r t₀ t₁ : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
    (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (x₀ x₁ : M)
    (hR : ∀ y, R / (r - s) ≤ metricScalarAt (S.family.metric s) y)
    (hL0 : t₀ - r ≤ L0 * (r - s)) (hL1 : t₁ - r ≤ L1 * (r - s))
    (hW : (riemannianWassersteinOne (S.family.metric r)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsr.le) ht₀ ht₀b x₀)
      (conjugateKernelProbability S.family.metric K hK (has.trans hsr.le) ht₁ ht₁b x₁)).toReal
        ≤ D * Real.sqrt (r - s))
    (y : M) :
    (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x₁ t₁ y s ≤
      kernelPowerComparisonSharpConstant (Module.finrank ℝ E) l R D L0 L1 *
        Real.exp (-(1 - l) * pointedNashEntropy S.family.metric K s t₀ x₀) *
        ((r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x₀ t₀ y s) ^ l := by
  let n := Module.finrank ℝ E
  let A := Real.sqrt ((n : ℝ) / 2 - R)
  let ρ := Real.sqrt (r - s)
  let q0 := Real.sqrt (Hn n * L0)
  let q1 := Real.sqrt (Hn n * L1)
  let q20 := Real.sqrt (2 * (Hn n * L0))
  let U0 := A * (q20 + q0) + (n : ℝ) / 2 * Real.log (1 + L0)
  let N0 := pointedNashEntropy S.family.metric K s t₀ x₀
  have hΔ : 0 < r - s := sub_pos.mpr hsr
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hΔ
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hroot (k : ℝ) (hk : 0 ≤ k) (t : ℝ) (L : ℝ≥0) (ht : t - r ≤ L * (r - s)) :
      Real.sqrt (k * (t - r)) ≤ Real.sqrt (k * L) * ρ := by
    calc
      _ ≤ Real.sqrt (k * (L * (r - s))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht hk)
      _ = _ := by rw [← mul_assoc, Real.sqrt_mul (by positivity)]
  have hroot0 := hroot (Hn n) (Hn_pos n).le t₀ L0 hL0
  have hroot1 := hroot (Hn n) (Hn_pos n).le t₁ L1 hL1
  have hroot20 := hroot (2 * Hn n) (mul_nonneg (by norm_num) (Hn_pos n).le) t₀ L0 hL0
  rw [mul_assoc, mul_assoc] at hroot20
  have hb := normalized_kernel_power_comparison_of_weight_bounds hl0 hl1 R
    (-N0 + A * (2 * q0 + D + q1)) (N0 + U0) D L0 L1 hsmall S hS hK hg hflow hcarrier
    has hsr ht₀ ht₁ ht₀b ht₁b x₀ x₁ hR hL0 hL1 hW (fun z₀ z₁ hz₀ hz₁ => by
      let : PseudoMetricSpace M := (S.family.metric r).toPseudoMetricSpace
      have hdist : dist z₀ z₁ ≤ (q0 + D + q1) * ρ := by
        have h := hz₀.dist_le_wassersteinOne_add hK (has.trans hsr.le) ht₀b ht₁b hz₁
        calc
          _ ≤ _ := h.trans (add_le_add (add_le_add hroot0 hW) hroot1)
          _ = _ := by ring
      constructor
      · intro p hp
        have hp' : dist z₀ p ≤ q20 * ρ := by
          have he : edist z₀ p ≤ ENNReal.ofReal
              (Real.sqrt (2 * (Hn n * (t₀ - r)))) := hp
          have hh := (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
            (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
          have hh' : dist z₀ p ≤ Real.sqrt (2 * (Hn n * (t₀ - r))) := by
            simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hh
          exact hh'.trans hroot20
        have h := pointedNashEntropy_sub_terminal_le_of_isHnCenter S hS hK hg
          hflow hcarrier has hsr ht₀ ht₀b hn (R / (r - s)) hR hz₀ p
        rw [sqrt_nash_coefficient_scaling _ hΔ] at h
        have hlog : Real.log ((t₀ - s) / (r - s)) ≤ Real.log (1 + L0) :=
          Real.log_le_log (div_pos (sub_pos.mpr (hsr.trans_le ht₀)) hΔ)
            ((div_le_iff₀ hΔ).mpr (by nlinarith only [hL0]))
        have hm := mul_le_mul_of_nonneg_left (add_le_add hroot0 hp')
          (div_nonneg hA hρ.le)
        have he : (A / ρ) * (q0 * ρ + q20 * ρ) = A * (q20 + q0) := by
          field_simp
          ring
        rw [he] at hm
        have hlog' := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (n : ℝ) / 2)
        change pointedNashEntropy S.family.metric K s r p - N0 ≤
          (A / ρ) * (Real.sqrt (Hn n * (t₀ - r)) + dist z₀ p) +
            (n : ℝ) / 2 * Real.log ((t₀ - s) / (r - s)) at h
        dsimp only [U0]
        linarith only [h, hm, hlog']
      · intro p
        have h := pointedNashEntropy_sub_le_of_isHnCenter S hS hK hg hflow hcarrier
          has hsr ht₀ ht₀b hn (R / (r - s)) hR hz₀ p
        rw [sqrt_nash_coefficient_scaling _ hΔ] at h
        have ht := (dist_triangle z₀ z₁ p).trans (add_le_add hdist le_rfl)
        have hm := mul_le_mul_of_nonneg_left (add_le_add hroot0 ht)
          (div_nonneg hA hρ.le)
        have he : (A / ρ) * (q0 * ρ + ((q0 + D + q1) * ρ + dist z₁ p)) =
            A * (2 * q0 + D + q1) + (A / ρ) * dist p z₁ := by
          rw [dist_comm z₁ p]
          field_simp
          ring
        rw [he] at hm
        change N0 - pointedNashEntropy S.family.metric K s r p ≤
          (A / ρ) * (Real.sqrt (Hn n * (t₀ - r)) + dist z₀ p) at h
        change -pointedNashEntropy S.family.metric K s r p ≤
          -N0 + A * (2 * q0 + D + q1) + (A / ρ) * dist p z₁
        linarith only [h, hm]) y
  have he : Real.exp (-N0 + A * (2 * q0 + D + q1) + l * (N0 + U0)) =
      Real.exp (A * (2 * q0 + D) + l * U0 + A * q1) *
        Real.exp (-(1 - l) * N0) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply hb.trans_eq
  rw [he]
  dsimp [kernelPowerComparisonSharpConstant, kernelPowerComparisonConstant, U0, q0, q1, q20,
    A, n, N0]
  ring

end RicciFlow.Bamler.Structure
