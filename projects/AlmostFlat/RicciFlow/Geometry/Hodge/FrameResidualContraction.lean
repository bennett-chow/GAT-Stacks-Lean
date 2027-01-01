/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameResidualEnergy
import RicciFlow.Geometry.Hodge.FrameResidualCoercivity
import RicciFlow.Geometry.Hodge.FrameCoframeCorrection
import RicciFlow.Geometry.Hodge.FrameBianchi
/-!
# Actual projected coframe residual contraction in covariant H1

The actual stationary coframe correction has residual R=Q2 d(theta+alpha)
and scalar s=delta(theta+alpha). The exact Euler multiplier p=delta R+ds
is retained and quantitatively estimated. Averaged Bianchi bounds dQ2T;
parallelness and the actual projection bound control d(Pi2 d alpha).
The exact residual identity then bounds dR. Mixed degree-two/scalar mean-zero
coercivity produces a summed covariant H1 bound of order torsion squared
times the true fluctuation energy, with an explicit nonsharp dimensional
constant. Existing projection absorption controls the parallel correction;
no extra t<=1 assumption, mean Jacobi identity, or torsion derivative is used.
This is the genuine L2 contraction; pointwise estimates are separate.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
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
  (hsmall : 9 * (3 * (Fintype.card ι : ℝ) ^ 4 + (Fintype.card ι : ℝ) ^ 6) * t ^ 2 * P ≤ 1 / 2)
  (hprojection : 36 * (5 * (Fintype.card ι : ℝ) ^ 5 + (Fintype.card ι : ℝ) ^ 6) * t ^ 2 *
    (8 * (P + 1)) ≤ 1 / 2)

include D hD ht hT b hP0 hP hsmall hprojection in
/-- Actual projected residuals contract in summed covariant H1 norm at torsion order. -/
theorem coframeResidual_norm_sq_le
    (α : ι → smoothMeanZeroFrameForms g X hframe horth 1)
    (hα : ∀ a (β : smoothMeanZeroFrameForms g X hframe horth 1),
      l2Pairing g 2
        (frameMeanComplement g X hframe horth 2
          (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + (α a).val)))
        (frameMeanComplement g X hframe horth 2 (exteriorDerivative β.val)) + l2Pairing g 0
        (codifferential g (coefficientRepresenter g X 1 (fun _ => a) + (α a).val))
        (codifferential g β.val) = 0) :
    let n := (Fintype.card ι : ℝ)
    ∑ a, (‖toFrameH1 g X 2 (frameMeanComplement g X hframe horth 2
        (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + (α a).val)))‖ ^ 2 +
      ‖toFrameH1 g X 0
        (codifferential g (coefficientRepresenter g X 1 (fun _ => a) + (α a).val))‖ ^ 2) ≤
    8 * (P + 1) * (1302 * n ^ 6 +
      (72 * (5 * n ^ 5 + n ^ 6) + 9 * (3 * n ^ 4 + n ^ 6)) * (1 + 2 * n ^ 2)) * t ^ 2 *
      frameTorsionFluctuationEnergy g X hframe horth := by
  intro n
  let q₁ := 9 * (3 * n ^ 4 + n ^ 6)
  let q₂ := 36 * (5 * n ^ 5 + n ^ 6)
  let C := 1 + 2 * n ^ 2
  let e := frameTorsionFluctuationEnergy g X hframe horth
  let η := fun a => coefficientRepresenter g X 1 (fun _ => a) + (α a).val
  let R := fun a => frameMeanComplement g X hframe horth 2 (exteriorDerivative (η a))
  let s := fun a => codifferential g (η a)
  let c := fun a => frameMeanProjection g X hframe horth 2
    (toFormL2 g 2 (exteriorDerivative (α a).val))
  let B := fun a => frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)
  let p := fun a => codifferential g (R a) + exteriorDerivative (s a)
  have hq₁ : 0 ≤ q₁ := by dsimp only [q₁, n]; positivity
  have hq₂ : 0 ≤ q₂ := by dsimp only [q₂, n]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have he : 0 ≤ e := Finset.sum_nonneg fun a _ => l2Pairing_self_nonneg g (B a)
  have hc (a : ι) : l2Pairing g 2 (c a) (c a) ≤ q₂ * t ^ 2 * ‖toFrameH1 g X 1 (α a).val‖ ^ 2 := by
    have h := frameMeanProjectionL2_exteriorDerivative_norm_sq_le
      g X hframe horth D hD ht hT (α a).val
    rw [← toFormL2_frameMeanProjection, toFormL2_norm_sq, toFormL2_norm_sq] at h
    have hv : l2Pairing g 1 (α a).val (α a).val ≤ ‖toFrameH1 g X 1 (α a).val‖ ^ 2 := by
      rw [toFrameH1_norm_sq]
      exact le_add_of_nonneg_right (formDerivativeEnergy_nonneg g X _)
    have h' : l2Pairing g 2 (c a) (c a) ≤ q₂ * t ^ 2 * l2Pairing g 1 (α a).val (α a).val := by
      convert h using 1
      dsimp only [q₂, n]; ring
    exact h'.trans (mul_le_mul_of_nonneg_left hv (mul_nonneg hq₂ (sq_nonneg t)))
  have hc_sum : ∑ a, l2Pairing g 2 (c a) (c a) ≤ C * e := by
    have ha := coframeCorrection_norm_sq_le g X hframe horth D hD ht hT P b hP0 hP
      hsmall hprojection α hα
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hc a)
    rw [← Finset.mul_sum] at hs
    have hmul := mul_le_mul_of_nonneg_left ha (mul_nonneg hq₂ (sq_nonneg t))
    have hpr := mul_le_mul_of_nonneg_right hprojection (mul_nonneg hC he)
    change q₂ * t ^ 2 * (8 * (P + 1)) * (C * e) ≤ (1 / 2) * (C * e) at hpr
    change _ ≤ q₂ * t ^ 2 * (16 * (P + 1) * C * e) at hmul
    exact hs.trans (hmul.trans (by nlinarith only [hpr]))
  have hdc (a : ι) : l2Pairing g 3 (exteriorDerivative (c a)) (exteriorDerivative (c a)) ≤
      q₂ * t ^ 2 * l2Pairing g 2 (c a) (c a) := by
    have hpar : ∀ x, D.alternating 2 (c a) x = 0 := by
      intro x
      dsimp only [c]
      exact alternating_frameMeanProjection_eq_zero g X hframe horth D hD _ x
    have h := ordinaryEnergy_le_of_parallel g X hframe horth D hD ht hT (c a) hpar
    have hn := l2Pairing_self_nonneg g (codifferential g (c a))
    have h' : l2Pairing g 3 (exteriorDerivative (c a)) (exteriorDerivative (c a)) +
        l2Pairing g 1 (codifferential g (c a)) (codifferential g (c a)) ≤
        q₂ * t ^ 2 * l2Pairing g 2 (c a) (c a) := by
      convert h using 1
      dsimp only [q₂, n]; ring
    linarith
  have hdc_sum : ∑ a, l2Pairing g 3 (exteriorDerivative (c a)) (exteriorDerivative (c a)) ≤
      q₂ * t ^ 2 * C * e := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hdc a)
    rw [← Finset.mul_sum] at h
    exact (h.trans (mul_le_mul_of_nonneg_left hc_sum
      (mul_nonneg hq₂ (sq_nonneg t)))).trans_eq (by ring)
  have hp_sum : ∑ a, l2Pairing g 1 (p a) (p a) ≤ q₁ * t ^ 2 * C * e := by
    have hp (a : ι) := projectedHodge_l2_le_torsion g X hframe horth D hD ht hT (η a) (hα a)
    have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hp a)
    change ∑ a, l2Pairing g 1 (p a) (p a) ≤
      ∑ a, q₁ * t ^ 2 * (l2Pairing g 2 (R a) (R a) + l2Pairing g 0 (s a) (s a)) at h
    rw [← Finset.mul_sum] at h
    have hr := sum_coframeResidual_energy_le g X hframe horth α hα
    exact (h.trans (mul_le_mul_of_nonneg_left hr (mul_nonneg hq₁ (sq_nonneg t)))).trans_eq (by ring)
  have hdR (a : ι) : l2Pairing g 3 (exteriorDerivative (R a)) (exteriorDerivative (R a)) ≤
      2 * l2Pairing g 3 (exteriorDerivative (B a)) (exteriorDerivative (B a)) +
        2 * l2Pairing g 3 (exteriorDerivative (c a)) (exteriorDerivative (c a)) := by
    have hd := coframeResidual_exteriorDerivative g X hframe horth a (α a).val
    change exteriorDerivative (R a) = exteriorDerivative (B a) - exteriorDerivative (c a) at hd
    rw [hd]
    have hn := l2Pairing_self_nonneg g (exteriorDerivative (B a) + exteriorDerivative (c a))
    have hs := l2Pairing_symm g (exteriorDerivative (B a)) (exteriorDerivative (c a))
    simp only [map_add, LinearMap.add_apply] at hn
    simp only [map_sub, LinearMap.sub_apply]
    linarith
  have hdR_sum : ∑ a, l2Pairing g 3 (exteriorDerivative (R a)) (exteriorDerivative (R a)) ≤
      (1302 * n ^ 6 + 2 * q₂ * C) * t ^ 2 * e := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hdR a)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    have hB := sum_exteriorDerivative_torsionFluctuation_l2_le g X hframe horth D hD ht hT
    change ∑ a, l2Pairing g 3 (exteriorDerivative (B a)) (exteriorDerivative (B a)) ≤
      651 * n ^ 6 * t ^ 2 * e at hB
    nlinarith only [h, hB, hdc_sum]
  have hs2 : q₂ * t ^ 2 * P ≤ 1 / 2 := by
    have hpp : P ≤ 8 * (P + 1) := by linarith
    exact (mul_le_mul_of_nonneg_left hpp (mul_nonneg hq₂ (sq_nonneg t))).trans hprojection
  have hr (a : ι) : ‖toFrameH1 g X 2 (R a)‖ ^ 2 + ‖toFrameH1 g X 0 (s a)‖ ^ 2 ≤
      8 * (P + 1) * (l2Pairing g 3 (exteriorDerivative (R a)) (exteriorDerivative (R a)) +
        l2Pairing g 1 (p a) (p a)) := by
    exact residual_norm_sq_le g D X hframe horth hD ht hT P b hP0 hP hs2
      ⟨R a, frameMeanComplement_mem_smoothMeanZero g X hframe horth _⟩
      ⟨s a, codifferential_one_mem_smoothMeanZero g X hframe horth _⟩
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hr a)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h
  have he' := add_le_add hdR_sum hp_sum
  have hmul := mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 8 * (P + 1))
  simp only [Finset.sum_add_distrib]
  refine h.trans (hmul.trans_eq ?_)
  dsimp only [q₁, q₂, C, e]
  ring
end DifferentialGeometry.Geometry.Hodge.Frame
