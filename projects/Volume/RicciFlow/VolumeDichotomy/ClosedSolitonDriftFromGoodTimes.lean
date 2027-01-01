/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSolitonDiracMomentScaling
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Recovering every required pair of times from one null exceptional set -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow
open scoped ENNReal NNReal Topology
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Each of two nonzero times can be moved off a given null set by one common
positive time dilation in (1/2,1). No independence of the two times is required. -/
theorem closedRegularTimes_exists_common_dilation {Z : Set ℝ} (null : volume Z = 0)
    {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    ∃ d ∈ Ioo (1/2 : ℝ) 1, d*s ∉ Z ∧ d*t ∉ Z := by
  have avoid {r : ℝ} (hr : r ≠ 0) : ∀ᵐ d : ℝ, d*r ∉ Z := by
    apply (measure_eq_zero_iff_ae_notMem (s := (· * r) ⁻¹' Z)).mp
    rw [Real.volume_preimage_mul_right hr,null,mul_zero]
  apply Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo (1/2 : ℝ) 1) ≠ 0 by rw [Real.volume_Ioo]; norm_num)
  exact ae_restrict_of_ae ((avoid hs).and (avoid ht))

/-- A first-moment bound on conull time pairs of a slightly larger band implies
the very same bound on every pair of times in the two closed observation bands
in the definition of the volume-dichotomy tangent trajectories. -/
theorem closedSoliton_all_time_drift_of_good_time_pairs
    {I : Set ℝ} {hI : IsSolitonTimes I} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
    {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (S : SolitonModel hI F μ X)
    {Z : Set ℝ} (null : volume Z = 0) (D : ℝ≥0) (x : X)
    (good : ∀ (s t : I) (st : s ≤ t), (s : ℝ) ∈ Icc (-3) (-(1 / 2)) →
      (t : ℝ) ∈ Icc (-2) (-(1 / 2)) → (s : ℝ) ∉ Z → (t : ℝ) ∉ Z →
      (∫⁻ z, edist (S.phiInv s x) z ∂F.kernel s t st (S.phiInv t x)) ≤
        (D * NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)) : ℝ≥0∞))
    (s t : I) (st : s ≤ t) (hs : (s : ℝ) ∈ Icc (-3) (-1))
    (ht : (t : ℝ) ∈ Icc (-2) (-1)) :
    (∫⁻ z, edist (S.phiInv s x) z ∂F.kernel s t st (S.phiInv t x)) ≤
      (D * NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)) : ℝ≥0∞) := by
  obtain ⟨d,dr,sg,tg⟩ := closedRegularTimes_exists_common_dilation null
    (hI.neg s.2).ne (hI.neg t.2).ne
  have dp : 0 < d := (by norm_num : (0 : ℝ) < 1/2).trans dr.1
  let c := NNReal.sqrt d.toNNReal
  have square : (c : ℝ)^2 = d := by
    change (NNReal.sqrt d.toNNReal : ℝ)^2 = d
    rw [← NNReal.coe_pow,NNReal.sq_sqrt,Real.coe_toNNReal _ dp.le]
  have cp : 0 < c := NNReal.sqrt_pos.mpr (Real.toNNReal_pos.mpr dp)
  have cs : c ≤ 1 := by
    change (c : ℝ) ≤ 1
    nlinarith only [square,dr.2]
  let u := hI.scaledTime c cp cs s
  let v := hI.scaledTime c cp cs t
  have eu : (u : ℝ) = d*s := congrArg (· * (s : ℝ)) square
  have ev : (v : ℝ) = d*t := congrArg (· * (t : ℝ)) square
  have band {z l : ℝ} (h : z ∈ Icc l (-1)) : d*z ∈ Icc l (-(1 / 2)) := by
    have zneg : z ≤ 0 := h.2.trans (by norm_num)
    have left : z ≤ d*z := by simpa only [one_mul] using mul_le_mul_of_nonpos_right dr.2.le zneg
    exact ⟨h.1.trans left,(mul_le_mul_of_nonneg_left h.2 dp.le).trans (by linarith only [dr.1])⟩
  have ord : u ≤ v := mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ t from st) (sq_nonneg (c : ℝ))
  have cap := good u v ord (eu ▸ band hs) (ev ▸ band ht) (eu ▸ sg) (ev ▸ tg)
  have duration : NNReal.sqrt (Real.toNNReal ((v : ℝ)-u)) =
      c * NNReal.sqrt (Real.toNNReal ((t : ℝ)-s)) := by
    change NNReal.sqrt (Real.toNNReal ((c : ℝ)^2 * t - (c : ℝ)^2 * s)) = _
    rw [← mul_sub,Real.toNNReal_mul (sq_nonneg _),← NNReal.coe_pow,Real.toNNReal_coe,
      NNReal.sqrt_mul,NNReal.sqrt_sq]
  rw [closedSoliton_dirac_moment_scaled S c cp cs s t st x,duration,ENNReal.coe_mul] at cap
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.mpr cp.ne') ENNReal.coe_ne_top).mp
  exact cap.trans_eq (by ring)

end RicciFlow.VolumeDichotomy
