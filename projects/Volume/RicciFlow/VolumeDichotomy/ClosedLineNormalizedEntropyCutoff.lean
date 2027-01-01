/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineEntropyTransport
import RicciFlow.VolumeDichotomy.PositiveSourceTimeTransition
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The normalized Nash integrand on an earlier spacetime band

For a kernel density k and the normalization c depending on the age of the
kernel, the density of its potential integral relative to slice volume is
-log(c k) k. The cutoff acts at c k. Thus the time normalization is retained
when two pole trajectories are compared after integration over time.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Truncate the normalized kernel potential integral where the dimensionless
density is small, while retaining the physical density multiplying the potential. -/
def closedLineTruncatedNashDensity (δ c z : ℝ) : ℝ :=
  positiveSourceTimeTransition δ δ (c*z) * (-Real.log (c*z) * z)

/-- At fixed age each truncated density is smooth as a function of the kernel,
including at its zero set. -/
theorem closedLineTruncatedNashDensity_contDiff {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (closedLineTruncatedNashDensity δ c) := by
  let η (w : ℝ) := w * positiveSourceTimeTransition δ δ w
  have hη : ContDiff ℝ ∞ η := contDiff_id.mul (positiveSourceTimeTransition_contDiff δ δ)
  have h := closedLine_truncated_entropy_profile_smooth hc hδ η hη (fun w hw => by
    simp only [η,positiveSourceTimeTransition_zero hδ hw.le,mul_zero])
  have he : (fun z => -Real.log (c*z) * η (c*z) / c) =
      closedLineTruncatedNashDensity δ c := by
    funext z
    dsimp only [η,closedLineTruncatedNashDensity]
    field_simp [hc.ne']
  rw [← he]
  exact h.div_const c

/-- The low-density truncation can be removed from the actual signed
potential integral, even when the normalization varies with the point of
integration. In a time band this is the varying heat-kernel normalization. -/
theorem closedLine_tendsto_normalized_entropy_of_cutoffs
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (c K : X → ℝ)
    (hc : ∀ᵐ x ∂μ, 0 < c x) (hK : ∀ᵐ x ∂μ, 0 ≤ K x)
    (hscale : AEStronglyMeasurable (fun x => c x * K x) μ)
    (hent : Integrable (fun x => -Real.log (c x * K x) * K x) μ)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, closedLineTruncatedNashDensity (δ n) (c x) (K x) ∂μ)
      atTop (𝓝 (∫ x, -Real.log (c x * K x) * K x ∂μ)) := by
  let f (x : X) := -Real.log (c x * K x) * K x
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => ((positiveSourceTimeTransition_contDiff (δ n) (δ n)).continuous
      |>.comp_aestronglyMeasurable hscale).mul hent.aestronglyMeasurable) hent.norm
  · intro n
    apply ae_of_all
    intro x
    change ‖positiveSourceTimeTransition (δ n) (δ n) (c x * K x) * f x‖ ≤ ‖f x‖
    rw [norm_mul,Real.norm_eq_abs]
    change |Real.smoothTransition ((c x * K x - δ n) / δ n)| * ‖f x‖ ≤ ‖f x‖
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · filter_upwards [hc,hK] with x hcx hkx
    have he : (fun n : ℕ => closedLineTruncatedNashDensity (δ n) (c x) (K x))
        =ᶠ[atTop] fun _ => f x := by
      rcases hkx.eq_or_lt with hz | hp
      · exact .of_forall fun _ => by simp [closedLineTruncatedNashDensity,f,← hz]
      · have hsmall := (hδlim.add hδlim).eventually
          (Iio_mem_nhds (show 0+0 < c x * K x by simpa using mul_pos hcx hp))
        filter_upwards [hsmall] with n hn
        change positiveSourceTimeTransition (δ n) (δ n) (c x * K x) * f x = f x
        rw [positiveSourceTimeTransition_one (hδ n) hn.le,one_mul]
    exact tendsto_const_nhds.congr' he.symm

/-- A bounded kernel on a strict compact age band gives one absolute bound
for all truncated entropy densities on that band. -/
theorem closedLine_uniform_truncated_nash_density_bound {a b M : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ δ c z, c ∈ Icc a b → z ∈ Icc 0 M →
      |closedLineTruncatedNashDensity δ c z| ≤ B := by
  let D := Icc a b ×ˢ Icc (0 : ℝ) M
  let F (p : ℝ × ℝ) := Real.negMulLog p.2 - Real.log p.1 * p.2
  have hF : ContinuousOn F D := (Real.continuous_negMulLog.comp continuous_snd).continuousOn.sub
    ((continuousOn_fst.log fun _ h => (ha.trans_le h.1.1).ne').mul continuousOn_snd)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF.abs
  refine ⟨max 0 B, le_max_left _ _,?_⟩
  intro δ c z hc hz
  have bound := hB (mem_image_of_mem (fun p => |F p|) (show (c,z) ∈ D from ⟨hc,hz⟩))
  have eq : -Real.log (c*z) * z = F (c,z) := by
    by_cases h : z = 0
    · simp [F,h]
    · rw [Real.log_mul (ha.trans_le hc.1).ne' h]
      dsimp only [F,Real.negMulLog_def]
      ring
  rw [closedLineTruncatedNashDensity,abs_mul,eq]
  change |Real.smoothTransition ((c*z-δ)/δ)| * |F (c,z)| ≤ max 0 B
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
    (bound.trans (le_max_right _ _))

end RicciFlow.VolumeDichotomy
