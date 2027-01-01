/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FamilyL2Bound
import RicciFlow.Geometry.Hodge.FrameCoframeCorrection

/-!
# Actual stationary correction energy under normalized volume

The genuine coframe corrector H1 estimate and the actual fluctuation norm bound
give its normalized L2 bound, including the empty manifold. This retains the
stationary smooth mean-zero corrector and uses no extra PDE or pointwise estimate.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
  (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
  (P b : ℝ) (hP0 : 0 ≤ P)
  (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f ^ 2) ≤
    P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
      (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f) ^ 2)
  (hsmall : 9 * (3 * (Fintype.card ι : ℝ) ^ 4 +
    (Fintype.card ι : ℝ) ^ 6) * t ^ 2 * P ≤ 1 / 2)
  (hprojection : 36 * (5 * (Fintype.card ι : ℝ) ^ 5 + (Fintype.card ι : ℝ) ^ 6) * t ^ 2 *
    (8 * (P + 1)) ≤ 1 / 2)


include D hD ht hT b hP0 hP hsmall hprojection in
/-- The actual stationary correction has a fluctuation-controlled normalized L2 bound. -/
theorem coframeCorrection_average_l2_le
    (α : ι → smoothMeanZeroFrameForms g X hframe horth 1)
    (hα : ∀ a (β : smoothMeanZeroFrameForms g X hframe horth 1),
      l2Pairing g 2
        (frameMeanComplement g X hframe horth 2
          (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + (α a).val)))
        (frameMeanComplement g X hframe horth 2 (exteriorDerivative β.val)) +
      l2Pairing g 0
        (codifferential g (coefficientRepresenter g X 1 (fun _ => a) + (α a).val))
        (codifferential g β.val) = 0)
    {u : ℝ} (hu : ∀ x, ∑ a, (normalizedMetric g 2).inner x
      (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a) x)
      (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a) x) ≤ u ^ 2) :
    ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ *
      (∑ a, l2Pairing g 1 (α a).val (α a).val) ≤
      16 * (P + 1) * (1 + 2 * (Fintype.card ι : ℝ) ^ 2) *
        u ^ 2 := by
  let V := ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹
  let C := 16 * (P + 1) * (1 + 2 * (Fintype.card ι : ℝ) ^ 2)
  have hV : 0 ≤ V := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hv : (∑ a, l2Pairing g 1 (α a).val (α a).val) ≤
      ∑ a, ‖toFrameH1 g X 1 (α a).val‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro a _
    rw [toFrameH1_norm_sq]
    exact le_add_of_nonneg_right (formDerivativeEnergy_nonneg g X _)
  have ha := coframeCorrection_norm_sq_le g X hframe horth D hD ht hT
    P b hP0 hP hsmall hprojection α hα
  have hB := sum_l2Pairing_average_le g
    (fun a => frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)) (sq_nonneg u) hu
  change V * frameTorsionFluctuationEnergy g X hframe horth ≤ u ^ 2 at hB
  have h := mul_le_mul_of_nonneg_left (hv.trans ha) hV
  change V * (∑ a, l2Pairing g 1 (α a).val (α a).val) ≤ C * u ^ 2
  exact h.trans ((show V * (C * frameTorsionFluctuationEnergy g X hframe horth) =
    C * (V * frameTorsionFluctuationEnergy g X hframe horth) by ring).trans_le
      (mul_le_mul_of_nonneg_left hB hC))
end DifferentialGeometry.Geometry.Hodge.Frame
