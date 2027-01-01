/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatIntegrabilityCounterexample
import RicciFlow.Bamler.MetricFlow.ParabolicRescaling

/-!
# The arXiv exponent in the Gaussian-profile estimate is false

Bamler, *Compactness theory of the space of super Ricci flows*, arXiv 2008.09298v2, label
`Prop_gradient_HF`(a), prints the Lipschitz factor `(t - s + T)^{-1}`. The journal version,
Proposition 3.12(a) (p. 1145), and Definition 3.1(6) in both editions have
`(t - s + T)^{-1/2}`. The journal factor is proved in `HeatGaussianProfile.lean`.

This file refutes the arXiv factor on an actual metric flow, at `T = 0`, with the constant
alternative restored and scaling coefficient `1`, so the exponent is the only remaining defect
(`not_forall_arXiv_exponent`). The argument is parabolic. On `signedFlow` the evolution of the
indicator of one near point takes the two values `3/8` and `7/16`. After parabolic rescaling by
`c` (distances times `c`, times times `c^2`), the factor `(t - s)^{-1}` forces the profile
preimage to be `16/c`-Lipschitz between two points whose preimages differ by a fixed positive
amount. This fails for large `c`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Bamler.MetricFlow.SignedBackward

/-- The indicator of the near point `near (0, true)`. -/
noncomputable def probeData : carrier → ℝ := ({near (0, true)} : Set carrier).indicator 1

/-- The base row gives the probe point mass `3/8`. -/
theorem baseRow_probe : baseRow {near (0, true)} = ENNReal.ofReal (3 / 8) := by
  rw [baseRow, Measure.sum_apply _ (measurableSet_singleton _)]
  simp only [Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  rw [tsum_eq_single (0, true) fun j hj => by
    simp [indicator, near_injective.ne hj]]
  simp [weight]

/-- The far row of index zero gives the probe point mass `7/16`. -/
theorem farRow_probe : farRow 0 {near (0, true)} = ENNReal.ofReal (7 / 16) := by
  have hne : near (0, false) ≠ near (0, true) := near_injective.ne (by simp)
  simp only [farRow, pairRow, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    baseRow_probe, Measure.dirac_apply' _ (measurableSet_singleton _), indicator,
    mem_singleton_iff, hne, ite_true, ite_false, Pi.one_apply, mul_one, mul_zero, add_zero]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The evolution of the probe at the origin is `3/8`. -/
theorem integral_probeData_origin : ∫ y, probeData y ∂row origin = 3 / 8 := by
  rw [probeData, integral_indicator_one (measurableSet_singleton _), row, level_origin,
    levelRow, measureReal_def, baseRow_probe, ENNReal.toReal_ofReal (by norm_num)]

/-- The evolution of the probe at the far point of index zero is `7/16`. -/
theorem integral_probeData_far : ∫ y, probeData y ∂row (far 0) = 7 / 16 := by
  rw [probeData, integral_indicator_one (measurableSet_singleton _), row, level_far,
    levelRow, measureReal_def, farRow_probe, ENNReal.toReal_ofReal (by norm_num)]

/-- The origin and the far point of index zero are at distance `16`. -/
theorem dist_origin_far : dist origin (far 0) = 16 := by
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(0 : ℝ) - farPt 0| = 16
  norm_num [farPt]

/-- The arXiv Lipschitz factor `(t - s + T)^{-1}` of `Prop_gradient_HF`(a) is false at `T = 0`,
even with the constant alternative restored and scaling coefficient `1`. -/
theorem not_forall_arXiv_exponent :
    ¬ ∀ (I : Set ℝ) (F : MetricFlow.{0} I) (s t : I) (hst : s < t) (u : F.Slice s → ℝ),
      Measurable u → (∀ y, u y ∈ Icc (0 : ℝ) 1) →
        (∃ k : ℝ, ∀ x, (∫ y, u y ∂F.kernel s t hst.le x) = k) ∨
          ∃ f : F.Slice t → ℝ, LipschitzWith (Real.toNNReal ((t : ℝ) - (s : ℝ)))⁻¹ f ∧
            ∀ x, (∫ y, u y ∂F.kernel s t hst.le x) = gaussianProfile (f x) := by
  intro h
  have h38 : (3 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have h716 : (7 / 16 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  set δ := gaussianQuantile ⟨7 / 16, h716⟩ - gaussianQuantile ⟨3 / 8, h38⟩ with hδ
  have hδpos : 0 < δ := by
    rw [hδ, sub_pos]
    exact gaussianProfileOrderIso.symm.strictMono (Subtype.mk_lt_mk.mpr (by norm_num))
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / δ)
  set c : ℝ≥0 := (N : ℝ≥0) + 1 with hc
  have hc0 : (0 : ℝ) < c := by positivity
  have : NeZero c := ⟨ne_of_gt (by positivity)⟩
  have hcN : 16 / (c : ℝ) < δ := by
    have h1 : 16 / δ < c := by
      rw [hc]
      push_cast
      linarith
    rw [div_lt_iff₀ hc0]
    rw [div_lt_iff₀ hδpos] at h1
    linarith
  let G := signedFlow.parabolicRescale c 0
  have hc2 : (c : ℝ) ^ 2 ≠ 0 := by positivity
  let s' : parabolicTimes times c 0 := ⟨0, by simp [parabolicTimes, times]⟩
  let t' : parabolicTimes times c 0 := ⟨(c : ℝ) ^ 2, by
    simp [parabolicTimes, times, hc2]⟩
  have hst : s' < t' := Subtype.coe_lt_coe.mp (show (0 : ℝ) < (c : ℝ) ^ 2 by positivity)
  have hpre : parabolicPreTime s' ≠ parabolicPreTime t' := by
    intro heq
    have := congrArg Subtype.val heq
    simp [s', t', hc2] at this
  let u' : G.Slice s' → ℝ := fun y => probeData y.val
  have hu' : Measurable u' := (measurable_of_countable probeData).comp ScaledMetric.measurable_val
  have hu01 : ∀ y, u' y ∈ Icc (0 : ℝ) 1 := fun y => by
    simp only [u', probeData]
    by_cases hy : y.val ∈ ({near (0, true)} : Set carrier) <;> simp [hy]
  have heval (x : carrier) : (∫ y, u' y ∂G.kernel s' t' hst.le
      (signedFlow.parabolicRescaleEquiv c 0 t' x)) = ∫ y, probeData y ∂row x := by
    rw [parabolicRescale_kernel_apply, integral_map_equiv]
    change (∫ y, probeData y ∂flowKernel _ _ (parabolicPreTime_le_iff.mpr hst.le) x) = _
    rw [flowKernel, ite_eq_right hpre, rowKernel_apply]
  rcases h _ G s' t' hst u' hu' hu01 with ⟨k, hk⟩ | ⟨f, hf, hfeq⟩
  · have h1 := hk (signedFlow.parabolicRescaleEquiv c 0 t' origin)
    have h2 := hk (signedFlow.parabolicRescaleEquiv c 0 t' (far 0))
    rw [heval, integral_probeData_origin] at h1
    rw [heval, integral_probeData_far] at h2
    linarith
  · set a := signedFlow.parabolicRescaleEquiv c 0 t' origin
    set b := signedFlow.parabolicRescaleEquiv c 0 t' (far 0)
    have hfa : f a = gaussianQuantile ⟨3 / 8, h38⟩ := by
      apply strictMono_gaussianProfile.injective
      rw [← hfeq, heval, integral_probeData_origin, gaussianProfile_gaussianQuantile]
    have hfb : f b = gaussianQuantile ⟨7 / 16, h716⟩ := by
      apply strictMono_gaussianProfile.injective
      rw [← hfeq, heval, integral_probeData_far, gaussianProfile_gaussianQuantile]
    have hd := hf.dist_le_mul b a
    rw [Real.dist_eq, hfa, hfb, dist_parabolicRescaleEquiv, dist_comm, dist_origin_far,
      abs_of_pos hδpos] at hd
    have hK : (((Real.toNNReal ((t' : ℝ) - (s' : ℝ)))⁻¹ : ℝ≥0) : ℝ) = ((c : ℝ) ^ 2)⁻¹ := by
      change (((Real.toNNReal ((c : ℝ) ^ 2 - 0))⁻¹ : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_inv, sub_zero, Real.coe_toNNReal _ (by positivity)]
    rw [hK] at hd
    have hle : δ ≤ 16 / (c : ℝ) := by
      calc δ ≤ ((c : ℝ) ^ 2)⁻¹ * (c * 16) := hd
        _ = 16 / c := by field_simp
    linarith

end Bamler.MetricFlow.SignedBackward
