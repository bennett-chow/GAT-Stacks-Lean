/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.SmoothedLaw
import RicciFlow.Probability.Gaussian.Quantile
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! # The actual signed Gaussian-smoothed quantile transport

The inverse of the actual noise CDF, composed with the variance-two Gaussian
CDF, transports that Gaussian to the actual signed noise law. Its derivative
and C2 regularity are proved from the mixture density. Original atoms, plateaus,
and signed values are retained. No geometric gradient estimate is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff

namespace ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

/-- The actual inverse-CDF transport, evaluated at real variance-two Gaussian
coordinates. The inverse is applied only to probabilities in `(0,1)`. -/
def gaussianSmoothedTransport (μ : Measure X) (h : X → ℝ) (ε x : ℝ) : ℝ :=
  Function.invFun (gaussianSmoothedCDF μ h ε) (cdf (gaussianReal 0 2) x)

variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {h : X → ℝ} {ε : ℝ}

private theorem cdf_invFun (hh : Continuous h) (hε : 0 < ε) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    gaussianSmoothedCDF μ h ε (Function.invFun (gaussianSmoothedCDF μ h ε) a) = a := by
  apply Function.invFun_eq
  change a ∈ Set.range (gaussianSmoothedCDF μ h ε)
  rw [range_gaussianSmoothedCDF (μ := μ) hh hε]
  exact ha

private theorem invFun_cdf (hh : Continuous h) (hε : 0 < ε) (z : ℝ) :
    Function.invFun (gaussianSmoothedCDF μ h ε) (gaussianSmoothedCDF μ h ε z) = z :=
  Function.leftInverse_invFun (strictMono_gaussianSmoothedCDF (μ := μ) hh hε).injective z

private theorem continuousAt_invFun (hh : Continuous h) (hε : 0 < ε) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (Function.invFun (gaussianSmoothedCDF μ h ε)) a := by
  apply tendsto_order.mpr
  have hm := strictMono_gaussianSmoothedCDF (μ := μ) hh hε
  constructor
  · intro b hb
    have hba : gaussianSmoothedCDF μ h ε b < a := by
      rw [← cdf_invFun (μ := μ) hh hε ha]
      exact hm hb
    filter_upwards [Ioo_mem_nhds ha.1 ha.2, Ioi_mem_nhds hba] with u hu hbu
    apply hm.lt_iff_lt.mp
    simpa only [cdf_invFun (μ := μ) hh hε hu, mem_Ioi] using hbu
  · intro b hb
    have hab : a < gaussianSmoothedCDF μ h ε b := by
      rw [← cdf_invFun (μ := μ) hh hε ha]
      exact hm hb
    filter_upwards [Ioo_mem_nhds ha.1 ha.2, Iio_mem_nhds hab] with u hu hub
    apply hm.lt_iff_lt.mp
    simpa only [cdf_invFun (μ := μ) hh hε hu, mem_Iio] using hub

private theorem hasDerivAt_invFun (hh : Continuous h) (hε : 0 < ε) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (Function.invFun (gaussianSmoothedCDF μ h ε))
      (gaussianSmoothedDensity μ h ε (Function.invFun (gaussianSmoothedCDF μ h ε) a))⁻¹ a := by
  apply HasDerivAt.of_local_left_inverse (continuousAt_invFun (μ := μ) hh hε ha)
    (hasDerivAt_gaussianSmoothedCDF (μ := μ) hh _)
    (gaussianSmoothedDensity_pos (μ := μ) hh hε _).ne'
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with u hu
  exact cdf_invFun (μ := μ) hh hε hu

/-- The actual smoothed CDF of the transported value is the source Gaussian CDF. -/
theorem gaussianSmoothedCDF_transport (hh : Continuous h) (hε : 0 < ε) (x : ℝ) :
    gaussianSmoothedCDF μ h ε (gaussianSmoothedTransport μ h ε x) =
      cdf (gaussianReal 0 2) x :=
  cdf_invFun (μ := μ) hh hε (cdf_gaussianReal_mem_Ioo 0 (v := 2) (by norm_num) x)

/-- Every signed real value is recovered using its actual smoothed probability. -/
theorem gaussianSmoothedTransport_gaussianQuantile (hh : Continuous h) (hε : 0 < ε) (z : ℝ) :
    gaussianSmoothedTransport μ h ε (gaussianQuantile 0 2 (gaussianSmoothedCDF μ h ε z)) = z := by
  rw [gaussianSmoothedTransport,
    cdf_gaussianQuantile 0 (by norm_num) (gaussianSmoothedCDF_mem_Ioo (μ := μ) hh hε z),
    invFun_cdf (μ := μ) hh hε]

/-- Continuity holds on the whole real source coordinate, including over atoms
or plateaus of the original distribution. -/
theorem continuous_gaussianSmoothedTransport (hh : Continuous h) (hε : 0 < ε) :
    Continuous (gaussianSmoothedTransport μ h ε) :=
  continuous_iff_continuousAt.mpr fun x =>
    (continuousAt_invFun (μ := μ) hh hε (cdf_gaussianReal_mem_Ioo 0 (v := 2) (by norm_num) x)).comp
      (continuous_cdf_gaussianReal 0 (by norm_num)).continuousAt

/-- The exact derivative uses the SAME strictly positive noise density. -/
theorem hasDerivAt_gaussianSmoothedTransport (hh : Continuous h) (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (gaussianSmoothedTransport μ h ε)
      (gaussianPDFReal 0 2 x /
        gaussianSmoothedDensity μ h ε (gaussianSmoothedTransport μ h ε x)) x := by
  have hd := (hasDerivAt_invFun (μ := μ) hh hε
    (cdf_gaussianReal_mem_Ioo 0 (v := 2) (by norm_num) x)).comp x
      (hasDerivAt_cdf_gaussianReal 0 (v := 2) (by norm_num) x)
  unfold gaussianSmoothedTransport
  convert! hd using 1
  simp only [div_eq_mul_inv, mul_comm]

/-- Strict monotonicity is inherited from the two actual cumulative distributions. -/
theorem strictMono_gaussianSmoothedTransport (hh : Continuous h) (hε : 0 < ε) :
    StrictMono (gaussianSmoothedTransport μ h ε) := by
  intro x y hxy
  apply (strictMono_gaussianSmoothedCDF (μ := μ) hh hε).lt_iff_lt.mp
  rw [gaussianSmoothedCDF_transport (μ := μ) hh hε, gaussianSmoothedCDF_transport (μ := μ) hh hε]
  exact strictMono_cdf_gaussianReal 0 (by norm_num) hxy

/-- C2 regularity follows from the proved derivative formula and C1 mixture
density; no global smoothness assumption on an inverse is supplied. -/
theorem contDiff_two_gaussianSmoothedTransport (hh : Continuous h) (hε : 0 < ε) :
    ContDiff ℝ 2 (gaussianSmoothedTransport μ h ε) := by
  let f := gaussianSmoothedTransport μ h ε
  let r := gaussianSmoothedDensity μ h ε
  have hd : deriv f = fun x => gaussianPDFReal 0 2 x / r (f x) :=
    funext fun x => (hasDerivAt_gaussianSmoothedTransport (μ := μ) hh hε x).deriv
  have hf : Continuous f := continuous_gaussianSmoothedTransport (μ := μ) hh hε
  have hr : Continuous r := continuous_gaussianSmoothedDensity (μ := μ) hh
  have hr0 (x : ℝ) : r (f x) ≠ 0 := (gaussianSmoothedDensity_pos (μ := μ) hh hε _).ne'
  have hf1 : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hasDerivAt_gaussianSmoothedTransport (μ := μ) hh hε x).differentiableAt,
      by rw [hd]; exact (continuous_gaussianPDFReal 0 2).div (hr.comp hf) hr0⟩
  have hF : deriv (gaussianSmoothedCDF μ h ε) = r :=
    funext fun x => (hasDerivAt_gaussianSmoothedCDF (μ := μ) hh x).deriv
  have hr1 : ContDiff ℝ 1 r := by
    rw [← hF]
    exact (contDiff_two_gaussianSmoothedCDF (μ := μ) hh).deriv'
  have hpdf : ContDiff ℝ 1 (gaussianPDFReal 0 2) := by
    unfold gaussianPDFReal
    fun_prop
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨hf1.differentiable (by norm_num), by simp, ?_⟩
  rw [hd]
  exact hpdf.div (hr1.comp hf1) hr0

private theorem preimage_transport_Iic (hh : Continuous h) (hε : 0 < ε) (z : ℝ) :
    gaussianSmoothedTransport μ h ε ⁻¹' Iic z =
      Iic (gaussianQuantile 0 2 (gaussianSmoothedCDF μ h ε z)) := by
  ext x
  change gaussianSmoothedTransport μ h ε x ≤ z ↔
    x ≤ gaussianQuantile 0 2 (gaussianSmoothedCDF μ h ε z)
  calc
    gaussianSmoothedTransport μ h ε x ≤ z ↔
        gaussianSmoothedCDF μ h ε (gaussianSmoothedTransport μ h ε x) ≤
          gaussianSmoothedCDF μ h ε z :=
      (strictMono_gaussianSmoothedCDF (μ := μ) hh hε).le_iff_le.symm
    _ ↔ cdf (gaussianReal 0 2) x ≤ gaussianSmoothedCDF μ h ε z := by
      rw [gaussianSmoothedCDF_transport (μ := μ) hh hε]
    _ ↔ cdf (gaussianReal 0 2) x ≤
        cdf (gaussianReal 0 2) (gaussianQuantile 0 2 (gaussianSmoothedCDF μ h ε z)) := by
      rw [cdf_gaussianQuantile 0 (by norm_num) (gaussianSmoothedCDF_mem_Ioo (μ := μ) hh hε z)]
    _ ↔ x ≤ gaussianQuantile 0 2 (gaussianSmoothedCDF μ h ε z) :=
      (strictMono_cdf_gaussianReal 0 (by norm_num)).le_iff_le

/-- The FULL signed pushforward law is the actual product law `h + ε Z`.
This is an equality of measures, rather than an equality of absolute moments. -/
theorem map_gaussianSmoothedTransport (hh : Continuous h) (hε : 0 < ε) :
    Measure.map (gaussianSmoothedTransport μ h ε) (gaussianReal 0 2) =
      gaussianSmoothedLaw μ h ε := by
  apply Measure.eq_of_cdf
  ext z
  rw [cdf_eq_real, Measure.real,
    Measure.map_apply (continuous_gaussianSmoothedTransport (μ := μ) hh hε).measurable
      measurableSet_Iic,
    preimage_transport_Iic (μ := μ) hh hε]
  change (gaussianReal 0 2).real (Iic (gaussianQuantile 0 2 (gaussianSmoothedCDF μ h ε z))) = _
  rw [← cdf_eq_real,
    cdf_gaussianQuantile 0 (by norm_num) (gaussianSmoothedCDF_mem_Ioo (μ := μ) hh hε z),
    cdf_gaussianSmoothedLaw (μ := μ) hh hε]

omit [T2Space X] in
private theorem noise_memLp (hh : Continuous h) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun q : X × ℝ => h q.1 + ε * q.2) p (μ.prod (gaussianReal 0 1)) :=
  ((hh.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).comp_fst
    (gaussianReal 0 1)).add
      (((memLp_id_gaussianReal' (μ := 0) (v := 1) p hp).comp_snd μ).const_mul ε)

/-- All finite Gaussian moments of the actual transport are supplied by the
compact input and actual independent Gaussian noise. -/
theorem gaussianSmoothedTransport_memLp (hh : Continuous h) (hε : 0 < ε)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (gaussianSmoothedTransport μ h ε) p (gaussianReal 0 2) := by
  have hm : Measurable (fun q : X × ℝ => h q.1 + ε * q.2) :=
    (hh.measurable.comp measurable_fst).add (measurable_const.mul measurable_snd)
  have hi : MemLp (id : ℝ → ℝ) p (gaussianSmoothedLaw μ h ε) := by
    unfold gaussianSmoothedLaw
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hm.aemeasurable).mpr
      (noise_memLp (μ := μ) hh p hp)
  rw [← map_gaussianSmoothedTransport (μ := μ) hh hε] at hi
  exact hi.comp_of_map (continuous_gaussianSmoothedTransport (μ := μ) hh hε).measurable.aemeasurable

/-- The actual signed mean is preserved, since the independent noise has mean zero. -/
theorem integral_gaussianSmoothedTransport (hh : Continuous h) (hε : 0 < ε) :
    (∫ x, gaussianSmoothedTransport μ h ε x ∂gaussianReal 0 2) = ∫ y, h y ∂μ := by
  have hm : Measurable (fun q : X × ℝ => h q.1 + ε * q.2) :=
    (hh.measurable.comp measurable_fst).add (measurable_const.mul measurable_snd)
  calc
    (∫ x, gaussianSmoothedTransport μ h ε x ∂gaussianReal 0 2) =
        ∫ z : ℝ, z ∂gaussianSmoothedLaw μ h ε := by
      rw [← map_gaussianSmoothedTransport (μ := μ) hh hε]
      simpa only [id_eq] using (integral_map (μ := gaussianReal 0 2)
        (continuous_gaussianSmoothedTransport (μ := μ) hh hε).measurable.aemeasurable
          (f := id) measurable_id.aestronglyMeasurable).symm
    _ = ∫ q : X × ℝ, (h q.1 + ε * q.2) ∂μ.prod (gaussianReal 0 1) := by
      unfold gaussianSmoothedLaw
      simpa only [id_eq] using (integral_map (μ := μ.prod (gaussianReal 0 1))
        hm.aemeasurable (f := id) measurable_id.aestronglyMeasurable)
    _ = ∫ y, ∫ w, (h y + ε * w) ∂gaussianReal 0 1 ∂μ :=
      integral_prod _ ((noise_memLp (μ := μ) hh 1 (by norm_num)).integrable le_rfl)
    _ = ∫ y, h y ∂μ := by
      congr 1
      funext y
      have hid : Integrable (fun w : ℝ => w) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by norm_num)).integrable le_rfl
      rw [integral_add (integrable_const _) (hid.const_mul ε),
        integral_const_mul, integral_id_gaussianReal]
      simp

/-- The powered absolute moment is transported by the SAME full signed law,
with actual integrability supplied for each positive finite exponent. -/
theorem integral_norm_rpow_gaussianSmoothedTransport (hh : Continuous h) (hε : 0 < ε)
    {p : ℝ} (hp : 0 < p) :
    Integrable (fun x => |gaussianSmoothedTransport μ h ε x| ^ p) (gaussianReal 0 2) ∧
      (∫ x, |gaussianSmoothedTransport μ h ε x| ^ p ∂gaussianReal 0 2) =
        ∫ q : X × ℝ, |h q.1 + ε * q.2| ^ p ∂μ.prod (gaussianReal 0 1) := by
  have hf := gaussianSmoothedTransport_memLp (μ := μ) hh hε (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hi : Integrable (fun x => |gaussianSmoothedTransport μ h ε x| ^ p)
      (gaussianReal 0 2) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
      hf.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  refine ⟨hi, ?_⟩
  have hc : Continuous (fun z : ℝ => |z| ^ p) :=
    continuous_abs.rpow_const (fun _ => Or.inr hp.le)
  have hm : Measurable (fun q : X × ℝ => h q.1 + ε * q.2) :=
    (hh.measurable.comp measurable_fst).add (measurable_const.mul measurable_snd)
  calc
    (∫ x, |gaussianSmoothedTransport μ h ε x| ^ p ∂gaussianReal 0 2) =
        ∫ z, |z| ^ p ∂gaussianSmoothedLaw μ h ε := by
      rw [← map_gaussianSmoothedTransport (μ := μ) hh hε,
        integral_map (continuous_gaussianSmoothedTransport (μ := μ) hh hε).measurable.aemeasurable
          hc.aestronglyMeasurable]
    _ = _ := by
      rw [gaussianSmoothedLaw, integral_map hm.aemeasurable hc.aestronglyMeasurable]

end ProbabilityTheory
