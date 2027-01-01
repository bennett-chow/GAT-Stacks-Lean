/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentDenseTrajectoryMoments

/-! # The actual Dirac-to-kernel moment under a common soliton dilation -/
noncomputable section
open Set MeasureTheory Bamler Bamler.MetricFlow
open scoped ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ} {hI : IsSolitonTimes I} {F : MetricFlow.{u} I}
  {μ : F.ConjugateHeatFlow} {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (S : SolitonModel hI F μ X)

/-- The genuine first moment on the physical earlier slice is its model-kernel
moment at logarithmic elapsed time multiplied by the earlier distance scale. -/
theorem closedSoliton_dirac_moment_eq_model (s t : I) (st : s ≤ t) (x : X) :
    (∫⁻ y, edist (S.phiInv s x) y ∂F.kernel s t st (S.phiInv t x)) =
      (solitonScale s : ℝ≥0∞) * ∫⁻ y, edist x y
        ∂(S.measure (Real.log ((s : ℝ)/t)) (Real.log_div_nonneg_of_le_of_neg st (hI.neg t.2)) x :
          Measure X) := by
  have pushed := S.map_phi_kernel s t st (S.phiInv t x)
  rw [S.phi_phiInv] at pushed
  have measurableDistance : Measurable (fun y : X => edist x y) :=
    (continuous_const.edist continuous_id : Continuous (fun y : X => edist x y)).measurable
  rw [← pushed,lintegral_map measurableDistance (S.measurable_phi s),
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply lintegral_congr
  intro y
  rw [edist_dist,S.dist_eq,S.phi_phiInv,ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal,← edist_dist]

/-- Scaling both times along the same actual action scales the first moment by
the distance factor, with no requirement that the moment be finite. -/
theorem closedSoliton_dirac_moment_scaled (c : ℝ≥0) (positive : 0 < c) (small : c ≤ 1)
    (s t : I) (st : s ≤ t) (x : X) :
    let s' := hI.scaledTime c positive small s
    let t' := hI.scaledTime c positive small t
    let le' : s' ≤ t' := mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ t from st)
      (sq_nonneg (c : ℝ))
    (∫⁻ y, edist (S.phiInv s' x) y ∂F.kernel s' t' le' (S.phiInv t' x)) =
      (c : ℝ≥0∞) * ∫⁻ y, edist (S.phiInv s x) y ∂F.kernel s t st (S.phiInv t x) := by
  intro s' t' le'
  rw [closedSoliton_dirac_moment_eq_model S s' t',closedSoliton_dirac_moment_eq_model S s t]
  have ratio : (s' : ℝ) / t' = (s : ℝ) / t :=
    mul_div_mul_left _ _ (pow_ne_zero 2 (NNReal.coe_pos.mpr positive).ne')
  have same := S.congr_measure (congrArg Real.log ratio)
    (hσ := Real.log_div_nonneg_of_le_of_neg le' (hI.neg t'.2))
    (hσ' := Real.log_div_nonneg_of_le_of_neg st (hI.neg t.2)) x
  rw [same,show solitonScale s' = c * solitonScale s from solitonScale_sq_mul c s,
    ENNReal.coe_mul,mul_assoc]

end RicciFlow.VolumeDichotomy
