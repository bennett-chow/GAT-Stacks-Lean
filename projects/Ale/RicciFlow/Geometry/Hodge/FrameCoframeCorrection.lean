/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameProjectionEstimate
/-!
# Simultaneous smooth projected correction of the actual coframe

The actual smooth mean-zero variational correctors of each metric coframe
component exist uniquely. Their summed covariant H1 energy is controlled by
actual torsion fluctuation alone, using the proved divergence-trace estimate.
The actual parallel term Pi2 d alpha consequently satisfies a quadratic
fluctuation bound. All energies use the genuine metric and volume; dividing
by volume gives the corresponding normalized bounds. The constants are
explicit and nonsharp. No differentiated torsion or uniform higher-Lq estimate
is assumed. Positive model dimension is needed only for the reused smooth
existence producer, not for either energy bound.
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
private theorem coframe_component_bound
    (a : ι) (α : smoothMeanZeroFrameForms g X hframe horth 1)
    (hα : ∀ β : smoothMeanZeroFrameForms g X hframe horth 1,
      l2Pairing g 2
        (frameMeanComplement g X hframe horth 2
          (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + α.val)))
        (frameMeanComplement g X hframe horth 2 (exteriorDerivative β.val)) +
      l2Pairing g 0
        (codifferential g (coefficientRepresenter g X 1 (fun _ => a) + α.val))
        (codifferential g β.val) = 0) :
    ‖toFrameH1 g X 1 α.val‖ ^ 2 ≤ 16 * (P + 1) *
      (l2Pairing g 2
        (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a))
        (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)) +
        l2Pairing g 0 (codifferential g (coefficientRepresenter g X 1 (fun _ => a)))
          (codifferential g (coefficientRepresenter g X 1 (fun _ => a)))) := by
  have h := smooth_projectedCorrection_norm_sq_le g D X hframe horth hD ht hT
    P b hP0 hP (k := 0) (by norm_num; exact hsmall) (by norm_num; exact hprojection)
    (coefficientRepresenter g X 1 (fun _ => a)) α (by
      intro β
      with_reducible exact hα β)
  dsimp only [frameTorsionForm]
  with_reducible exact h

include D hD ht hT b hP0 hP hsmall hprojection in
/-- Simultaneous actual coframe corrections have total H1 energy controlled by fluctuation. -/
theorem coframeCorrection_norm_sq_le
    (α : ι → smoothMeanZeroFrameForms g X hframe horth 1)
    (hα : ∀ a (β : smoothMeanZeroFrameForms g X hframe horth 1),
      l2Pairing g 2
        (frameMeanComplement g X hframe horth 2
          (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + (α a).val)))
        (frameMeanComplement g X hframe horth 2 (exteriorDerivative β.val)) +
      l2Pairing g 0
        (codifferential g (coefficientRepresenter g X 1 (fun _ => a) + (α a).val))
        (codifferential g β.val) = 0) :
    ∑ a, ‖toFrameH1 g X 1 (α a).val‖ ^ 2 ≤
      16 * (P + 1) * (1 + 2 * (Fintype.card ι : ℝ) ^ 2) *
        frameTorsionFluctuationEnergy g X hframe horth := by
  let B (a : ι) := frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)
  let delta (a : ι) := codifferential g (coefficientRepresenter g X 1 (fun _ => a))
  have ha (a : ι) : ‖toFrameH1 g X 1 (α a).val‖ ^ 2 ≤ 16 * (P + 1) *
      (l2Pairing g 2 (B a) (B a) + l2Pairing g 0 (delta a) (delta a)) := by
    exact coframe_component_bound g X hframe horth D hD ht hT P b hP0 hP
      hsmall hprojection a (α a) (hα a)
  have sum_bound (f u v : ι → ℝ) (c k : ℝ)
      (hc : 0 ≤ c) (hf : ∀ a, f a ≤ c * (u a + v a))
      (hv : ∑ a, v a ≤ k * ∑ a, u a) :
      ∑ a, f a ≤ c * (1 + k) * ∑ a, u a := by
    calc
      _ ≤ ∑ a, c * (u a + v a) := Finset.sum_le_sum fun a _ => hf a
      _ = c * (∑ a, u a + ∑ a, v a) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ c * (∑ a, u a + k * ∑ a, u a) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) hc
      _ = _ := by ring
  exact sum_bound (fun a => ‖toFrameH1 g X 1 (α a).val‖ ^ 2)
    (fun a => l2Pairing g 2 (B a) (B a)) (fun a => l2Pairing g 0 (delta a) (delta a))
    (16 * (P + 1)) (2 * (Fintype.card ι : ℝ) ^ 2) (by positivity) ha
    (sum_codifferential_coframe_l2_le_fluctuation g X hframe horth)

include D hD ht hT b hP0 hP hsmall hprojection in
/-- The actual parallel exterior-derivative correction is quadratic in torsion fluctuation. -/
theorem coframeCorrection_projection_norm_sq_le
    (α : ι → smoothMeanZeroFrameForms g X hframe horth 1)
    (hα : ∀ a (β : smoothMeanZeroFrameForms g X hframe horth 1),
      l2Pairing g 2
        (frameMeanComplement g X hframe horth 2
          (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + (α a).val)))
        (frameMeanComplement g X hframe horth 2 (exteriorDerivative β.val)) +
      l2Pairing g 0
        (codifferential g (coefficientRepresenter g X 1 (fun _ => a) + (α a).val))
        (codifferential g β.val) = 0) :
    ∑ a, l2Pairing g 2
      (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (exteriorDerivative (α a).val)))
      (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (exteriorDerivative (α a).val))) ≤
      (6 * (Fintype.card ι : ℝ) ^ 4 + 3 * (Fintype.card ι : ℝ) ^ 2) *
        ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ *
        (16 * (P + 1) * (1 + 2 * (Fintype.card ι : ℝ) ^ 2)) *
        (frameTorsionFluctuationEnergy g X hframe horth) ^ 2 := by
  let e := frameTorsionFluctuationEnergy g X hframe horth
  let c := (6 * (Fintype.card ι : ℝ) ^ 4 + 3 * (Fintype.card ι : ℝ) ^ 2) *
    ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹
  have he : 0 ≤ e := Finset.sum_nonneg fun a _ => l2Pairing_self_nonneg g _
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hv : (∑ a, l2Pairing g 1 (α a).val (α a).val) ≤
      ∑ a, ‖toFrameH1 g X 1 (α a).val‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro a _
    rw [toFrameH1_norm_sq]
    exact le_add_of_nonneg_right (formDerivativeEnergy_nonneg g X _)
  have ha := coframeCorrection_norm_sq_le g X hframe horth D hD ht hT
    P b hP0 hP hsmall hprojection α hα
  calc
    _ ≤ ∑ a, c * e * l2Pairing g 1 (α a).val (α a).val := by
      apply Finset.sum_le_sum
      intro a _
      exact frameMeanProjection_exteriorDerivative_l2_le_fluctuation g X hframe horth (α a)
    _ = c * e * ∑ a, l2Pairing g 1 (α a).val (α a).val := (Finset.mul_sum ..).symm
    _ ≤ c * e * (16 * (P + 1) * (1 + 2 * (Fintype.card ι : ℝ) ^ 2) * e) :=
      mul_le_mul_of_nonneg_left (hv.trans ha) (mul_nonneg hc he)
    _ = _ := by
      have h (c e a : ℝ) : c * e * (a * e) = c * a * e ^ 2 := by ring
      exact h _ _ _

include D hD ht hT P b hP0 hP hsmall hprojection in
/-- The actual smooth metric coframe has a unique simultaneous projected stationary correction. -/
theorem existsUnique_coframeCorrection [NeZero (Module.finrank ℝ E)] :
    ∃! α : ι → smoothMeanZeroFrameForms g X hframe horth 1,
      ∀ a (β : smoothMeanZeroFrameForms g X hframe horth 1),
        l2Pairing g 2
          (frameMeanComplement g X hframe horth 2
            (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + (α a).val)))
          (frameMeanComplement g X hframe horth 2 (exteriorDerivative β.val)) +
        l2Pairing g 0
          (codifferential g (coefficientRepresenter g X 1 (fun _ => a) + (α a).val))
          (codifferential g β.val) = 0 := by
  have he (a : ι) := existsUnique_smooth_projectedCorrection g D X hframe horth hD ht hT
    P b hP0 hP (k := 0) (by norm_num; exact hsmall) (by norm_num; exact hprojection)
    (coefficientRepresenter g X 1 (fun _ => a))
  choose α hα huniq using he
  refine ⟨α, ?_, ?_⟩
  · intro a β
    with_reducible exact hα a β
  · intro β hβ
    funext a
    apply huniq a (β a)
    intro γ
    with_reducible exact hβ a γ

end DifferentialGeometry.Geometry.Hodge.Frame
