/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Integration.Integral.LocalIntegrationByParts
import DifferentialGeometry.Analysis.Calculus.ContDiff.Lipschitz

/-! # Local classical equations act on their literal compact adjoint tests -/

noncomputable section
open Set MeasureTheory DifferentialGeometry.Analysis
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Two integrations by parts require smoothness only on the actual test domain.
The second-order directions are reversed on the formal adjoint. -/
theorem integral_compact_second_order_adjoint
    {Ω : Set E} (op : IsOpen Ω) {u a φ : E → ℝ}
    (su : ContDiffOn ℝ ∞ u Ω) (sa : ContDiffOn ℝ ∞ a Ω)
    (sφ : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ)
    (sub : tsupport φ ⊆ Ω) (v w : E) :
    (∫ x, u x * fderiv ℝ (fderiv ℝ (fun y => a y * φ y)) x w v ∂μ) =
      ∫ x, a x * fderiv ℝ (fderiv ℝ u) x v w * φ x ∂μ := by
  have st : ContDiff ℝ 2 (fun y => a y * φ y) :=
    ((sa.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).mul
      (sφ.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).contDiffOn).contDiff_of_tsupport_subset
        op (tsupport_mul_subset_right.trans sub)
  have support : tsupport (fun y => a y * φ y) ⊆ Ω :=
    tsupport_mul_subset_right.trans sub
  have hd := integral_fderiv_fderiv_mul_eq_of_locallyLipschitzOn_fderiv
    (μ := μ) op (su.differentiableOn (by simp))
    ((su.fderiv_of_isOpen op (m := 1) (by simp)).locallyLipschitzOn_of_isOpen op)
    st compact.mul_left support v w
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero] at hd
  · convert hd.symm using 1
    congr 1
    ext x
    ring
  · intro x hx
    have second : fderiv ℝ (fderiv ℝ (fun z => a z * φ z)) x w v = 0 := by
      have hz : fderiv ℝ (fun z => a z * φ z) =ᶠ[𝓝 x] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx ((tsupport_fderiv_subset ℝ).trans
          support h)))
      rw [hz.fderiv_eq]
      simp
    rw [second, mul_zero]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (support h)), mul_zero]

/-- One integration by parts on the same open domain and the same compact test. -/
theorem integral_compact_first_order_adjoint
    {Ω : Set E} (op : IsOpen Ω) {u b φ : E → ℝ}
    (su : ContDiffOn ℝ ∞ u Ω) (sb : ContDiffOn ℝ ∞ b Ω)
    (sφ : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ)
    (sub : tsupport φ ⊆ Ω) (v : E) :
    (∫ x, u x * fderiv ℝ (fun y => b y * φ y) x v ∂μ) =
      -(∫ x, b x * fderiv ℝ u x v * φ x ∂μ) := by
  have st : ContDiff ℝ 1 (fun y => b y * φ y) :=
    ((sb.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).mul
      (sφ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contDiffOn).contDiff_of_tsupport_subset
        op (tsupport_mul_subset_right.trans sub)
  have support : tsupport (fun y => b y * φ y) ⊆ Ω :=
    tsupport_mul_subset_right.trans sub
  have hd := integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn (μ := μ)
    op (su.of_le (by simp)) st compact.mul_left support v
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero] at hd
  · convert hd using 1
    congr 2
    ext x
    ring
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (support h)), mul_zero]
  · intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (support h)), zero_apply, mul_zero]

end RicciFlow.VolumeDichotomy.Closing
