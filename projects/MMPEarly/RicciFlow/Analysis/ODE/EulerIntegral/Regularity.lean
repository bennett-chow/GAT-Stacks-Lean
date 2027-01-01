/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.EulerIntegral.Local
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FiniteIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Euler regularity on the original open interval

The fixed nonnegative weight is absorbed into a finite measure on `[0, 1]`.
Thus finite-order regularity uses no derivative of the weight at zero and no
extra derivative of the forcing. All conclusions use the same open interval.
-/

noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff

namespace EulerIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weighted averaging preserves every finite differentiability order and
smoothness on an open interval containing zero. The input may be arbitrary
outside that interval. -/
theorem contDiffOn_average_Ioo (n : ℕ∞) {l a b : ℝ} (hl : 0 ≤ l)
    (ha : a < 0) (hb : 0 < b) {F : ℝ → E} (hF : ContDiffOn ℝ n F (Ioo a b)) :
    ContDiffOn ℝ n (average l F) (Ioo a b) := by
  let ν : Measure (Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
  have : IsFiniteMeasureOnCompacts ν :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe measurableSet_Icc)
  let w : Icc (0 : ℝ) 1 → ℝ := fun t => (t : ℝ) ^ l
  have hw : Continuous w := (Real.continuous_rpow_const hl).comp continuous_subtype_val
  have hwi : Integrable w ν :=
    integrableOn_univ.mp (hw.continuousOn.integrableOn_compact isCompact_univ)
  let μ : Measure (Icc (0 : ℝ) 1) := ν.withDensity (fun t => ENNReal.ofReal (w t))
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hwi.2
  let Ω : Set (ℝ × ℝ) := {p | p.1 * p.2 ∈ Ioo a b}
  have hΩ : IsOpen Ω := isOpen_Ioo.preimage (continuous_fst.mul continuous_snd)
  have hsub : Ioo a b ×ˢ Icc (0 : ℝ) 1 ⊆ Ω := by
    intro p hp
    change p.1 * p.2 ∈ Ioo a b
    simpa only [smul_eq_mul, mul_comm] using
      (convex_Ioo a b).smul_mem_of_zero_mem ⟨ha, hb⟩ hp.1 hp.2
  have hf : ContDiffOn ℝ n (fun p : ℝ × ℝ => F (p.1 * p.2)) Ω :=
    hF.comp (contDiffOn_fst.mul contDiffOn_snd) (fun _ hp => hp)
  have hi := DifferentialGeometry.Integral.Measure.contDiffOn_integral_subtype_of_isCompact
    n isCompact_Icc μ isOpen_Ioo hΩ hsub hf
  apply hi.congr
  intro s _
  change average l F s = ∫ t : Icc (0 : ℝ) 1, F (s * (t : ℝ)) ∂μ
  dsimp only [μ]
  erw [integral_withDensity_eq_integral_toReal_smul (μ := ν)
    (ENNReal.measurable_ofReal.comp hw.measurable) (Filter.Eventually.of_forall
      (fun _ => ENNReal.ofReal_lt_top))]
  dsimp only [w, Function.comp_apply]
  have hwreal (t : Icc (0 : ℝ) 1) :
      (ENNReal.ofReal ((t : ℝ) ^ l)).toReal = (t : ℝ) ^ l :=
    ENNReal.toReal_ofReal (Real.rpow_nonneg t.property.1 _)
  simp_rw [hwreal]
  dsimp only [ν]
  rw [integral_subtype_comap (μ := volume) (s := Icc (0 : ℝ) 1)
    measurableSet_Icc (fun t : ℝ => t ^ l • F (s * t)), integral_Icc_eq_integral_Ioc]
  exact intervalIntegral.integral_of_le zero_le_one

/-- Local continuity alone gives the full derivative at each interior point;
compact buffer intervals are chosen inside the same stated open domain. -/
theorem hasDerivAt_primitive_Ioo [CompleteSpace E] {l a b : ℝ} (hl : 0 ≤ l)
    (ha : a < 0) (hb : 0 < b) {F : ℝ → E} (hF : ContinuousOn F (Ioo a b))
    {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt (primitive l F) (F s - l • average l F s) s := by
  obtain ⟨a', haa', ha'⟩ := exists_between (lt_min ha hs.1)
  obtain ⟨b', hb', hb'b⟩ := exists_between (max_lt hb hs.2)
  have hsub : Icc a' b' ⊆ Ioo a b := by
    intro t ht
    exact ⟨haa'.trans_le ht.1, ht.2.trans_lt hb'b⟩
  exact hasDerivAt_primitive_Icc hl (lt_min_iff.mp ha').1.le
    (max_lt_iff.mp hb').1.le (hF.mono hsub)
    ⟨(lt_min_iff.mp ha').2, (max_lt_iff.mp hb').2⟩

/-- The Euler primitive gains one derivative on the unchanged open interval,
including at zero, without any extra input derivative or endpoint extension. -/
theorem contDiffOn_primitive_succ_Ioo [CompleteSpace E] (n : ℕ) {l a b : ℝ}
    (hl : 0 ≤ l) (ha : a < 0) (hb : 0 < b) {F : ℝ → E}
    (hF : ContDiffOn ℝ n F (Ioo a b)) :
    ContDiffOn ℝ (n + 1) (primitive l F) (Ioo a b) := by
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨?_, by simp, ?_⟩
  · intro s hs
    have hd := hasDerivAt_primitive_Ioo hl ha hb hF.continuousOn hs
    exact hd.differentiableAt.differentiableWithinAt
  · apply (hF.sub ((contDiffOn_average_Ioo n hl ha hb hF).const_smul l)).congr
    intro s hs
    exact (hasDerivAt_primitive_Ioo hl ha hb hF.continuousOn hs).deriv

/-- Smooth forcing gives a smooth filled primitive on the same interval. -/
theorem contDiffOn_primitive_Ioo {l a b : ℝ} (hl : 0 ≤ l) (ha : a < 0)
    (hb : 0 < b) {F : ℝ → E} (hF : ContDiffOn ℝ ∞ F (Ioo a b)) :
    ContDiffOn ℝ ∞ (primitive l F) (Ioo a b) :=
  contDiffOn_id.smul (contDiffOn_average_Ioo ⊤ hl ha hb hF)

end EulerIntegral
