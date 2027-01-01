/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.TangentReferenceKernelDistance
import RicciFlow.VolumeDichotomy.PhysicalCoreRadiusAtMassiveCenters
import RicciFlow.VolumeDichotomy.BoundedTransportRetainsBallMass

/-! # Fixed physical cores at centers selected by a different terminal pole -/
noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.ProbabilityMeasure Bamler Bamler.MetricFlow
open scoped NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- On a bounded physical time band one radius about any center with interior
kernel mass at least `β` captures more than `1 - δ` of the original pole
measure. The radius precedes the varying earlier time and center. -/
theorem exists_physical_core_about_every_massive_interior_kernel_center
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (conc : F.IsHConcentrated H)
    (b T : I) (order : b ≤ T) (z : F.Slice b) (p : F.Slice T)
    (a r β δ : ℝ) (hr : 0 < r) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (s : I) (_ : a ≤ (s : ℝ)) (sb : s ≤ b) (x : F.Slice s),
      β ≤ (F.kernel s b sb z).real (ball x r) →
        1 - δ < (F.kernel s T (sb.trans order) p).real (ball x A) := by
  have finite := F.wassersteinOnePrimal_dirac_kernelProbability_ne_top conc b T order p z
  obtain ⟨D, larger, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp finite.lt_top
  obtain ⟨B, hB, compare⟩ := exists_radius_retaining_mass_of_bounded_transport.{u} r β hr hβ D
  let V := Real.toNNReal ((H : ℝ) * ((T : ℝ) - a))
  obtain ⟨A, pos, tight⟩ := exists_uniform_mass_core_radius_of_variance.{u} V B
    (β / 2) δ hB.le (half_pos hβ) hδ
  refine ⟨A, pos, ?_⟩
  intro s early sb x mass
  let law := F.kernelProbability s T (sb.trans order) p
  have moved := (wassersteinOnePrimal_two_terminal_kernels_le F s b T sb order z p).trans larger.le
  have heavy := compare (F.kernelProbability s b sb z) law x moved mass
  have variance : metricVariance law.toMeasure law.toMeasure ≤ (V : ℝ≥0∞) := by
    have pair := conc s T (sb.trans order) p p
    simp only [edist_self, zero_pow (by decide : 2 ≠ 0), zero_add] at pair
    exact pair.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (sub_le_sub_left early _) H.coe_nonneg))
  exact tight law x variance heavy

end RicciFlow.VolumeDichotomy
