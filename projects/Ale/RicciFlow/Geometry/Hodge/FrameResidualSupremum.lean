/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCorrectionL2Bound
import RicciFlow.Geometry.Hodge.FrameResidualSource
import RicciFlow.Geometry.Hodge.FrameResidualContraction
import RicciFlow.Geometry.Hodge.FrameCoupledSupremum

/-!
# Actual stationary coframe residual contraction in supremum norm

The same smooth mean-zero stationary coframe corrector has a pointwise coupled
residual bound of order torsion squared times fluctuation squared. The actual
Bianchi and finite multiplier source estimates, normalized correction energy,
H1 residual contraction, and coupled Moser theorem supply every analytic step.

The constants depend explicitly only on frame dimension, scalar variance and
normalized scalar Sobolev data. The original metric and volume are retained.
No source bound, solution supremum, derivative of torsion or independent control
of delta R and d s is assumed. The squared conclusion includes arbitrary real
fluctuation parameter and empty manifolds; positive volume is obtained from the
evaluation point. Existence of this stationary corrector is a separate proved
producer, and the original witness remains available for equivariance.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Geometry.Operator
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

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
include D hD ht hT b hP0 hP hsmall hprojection in
/-- The true stationary coframe residual has a uniform quadratic fluctuation bound. -/
theorem coframeResidual_pointwise_norm_sq_le
    (α : ι → smoothMeanZeroFrameForms g X hframe horth 1)
    (hα : ∀ a (β : smoothMeanZeroFrameForms g X hframe horth 1),
      l2Pairing g 2
        (frameMeanComplement g X hframe horth 2
          (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + (α a).val)))
        (frameMeanComplement g X hframe horth 2 (exteriorDerivative β.val)) +
      l2Pairing g 0
        (codifferential g (coefficientRepresenter g X 1 (fun _ => a) + (α a).val))
        (codifferential g β.val) = 0)
    (ht1 : t ≤ 1)
    {u : ℝ} (hu : ∀ x, ∑ a, (normalizedMetric g 2).inner x
      (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a) x)
      (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a) x) ≤ u ^ 2)
    {S κ : ℝ} (hS : 0 ≤ S) (hκ : 1 < κ)
    (hsob : ∀ f : C^∞⟮I, M; ℝ⟯,
      (∫ x, ‖f x‖ ^ (2 * κ) ∂(ENNReal.ofReal
        ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹) •
          riemannianVolumeMeasure I M g) ^ κ⁻¹ ≤
      S * ((∫ x, ‖f x‖ ^ 2 ∂(ENNReal.ofReal
        ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹) •
          riemannianVolumeMeasure I M g) +
        ∫ x, normGradSqFun g f x ∂(ENNReal.ofReal
          ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹) •
            riemannianVolumeMeasure I M g)) :
    let n := (Fintype.card ι : ℝ)
    let L := 16 * (P + 1) * (1 + 2 * n ^ 2)
    let Cs := 2604 * n ^ 6 + 9 * (3 * n ^ 4 + n ^ 6) * (1 + 2 * n ^ 2) +
      1944 * n ^ 5 * (5 * n ^ 5 + n ^ 6) * L
    let Cr := 8 * (P + 1) * (1302 * n ^ 6 +
      (72 * (5 * n ^ 5 + n ^ 6) + 9 * (3 * n ^ 4 + n ^ 6)) * (1 + 2 * n ^ 2))
    let A := (8 / 3 : ℝ) * (1926 * n ^ 6 + 315 * n ^ 5 + 80 * n + 41)
    let C := max 1 (S * (1 + A))
    let K := Real.exp (Real.log C / (2 * (1 - κ⁻¹)) +
      2 * Real.log κ * (κ⁻¹ / (1 - κ⁻¹) ^ 2))
    let η := fun a => coefficientRepresenter g X 1 (fun _ => a) + (α a).val
    let R := fun a => frameMeanComplement g X hframe horth 2 (exteriorDerivative (η a))
    let s := fun a => codifferential g (η a)
    ∀ x, (∑ a, ((normalizedMetric g 2).inner x (R a x) (R a x) +
      (normalizedMetric g 0).inner x (s a x) (s a x))) ≤
      (K ^ 2 * (Cs + Cr)) * t ^ 2 * u ^ 2 := by
  intro n L Cs Cr A C K η R s x
  let B := fun a => frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)
  let V := ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹
  let e := frameTorsionFluctuationEnergy g X hframe horth
  let ea := ∑ a, l2Pairing g 1 (α a).val (α a).val
  let er := ∑ a, (l2Pairing g 2 (R a) (R a) + l2Pairing g 0 (s a) (s a))
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hV : 0 ≤ V := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hCs : 0 ≤ Cs := by dsimp only [Cs]; positivity
  have hCr : 0 ≤ Cr := by dsimp only [Cr]; positivity
  have he := sum_l2Pairing_average_le g B (sq_nonneg u) hu
  change V * e ≤ u ^ 2 at he
  have ha := coframeCorrection_average_l2_le g X hframe horth D hD ht hT
    P b hP0 hP hsmall hprojection α hα hu
  change V * ea ≤ L * u ^ 2 at ha
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left ht2 (sq_nonneg t)]
  have hF (y : M) : (∑ a, ((normalizedMetric g 3).inner y (exteriorDerivative (R a) y)
        (exteriorDerivative (R a) y) + (normalizedMetric g 1).inner y
        ((codifferential g (R a) + exteriorDerivative (s a)) y)
        ((codifferential g (R a) + exteriorDerivative (s a)) y))) ≤ Cs * t ^ 2 * u ^ 2 := by
    have hh := sum_coframeResidual_source_pointwise_le g X hframe horth D hD ht hT α hα y
    change (∑ a, ((normalizedMetric g 3).inner y (exteriorDerivative (R a) y)
        (exteriorDerivative (R a) y) + (normalizedMetric g 1).inner y
        ((codifferential g (R a) + exteriorDerivative (s a)) y)
        ((codifferential g (R a) + exteriorDerivative (s a)) y))) ≤
      (2592 * n ^ 6 + 9 * (3 * n ^ 4 + n ^ 6) * (1 + 2 * n ^ 2)) * t ^ 2 * V * e +
      12 * n ^ 6 * t ^ 2 * ∑ a, (normalizedMetric g 2).inner y (B a y) (B a y) +
      1944 * n ^ 5 * (5 * n ^ 5 + n ^ 6) * t ^ 4 * V * ea at hh
    have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤
      (2592 * n ^ 6 + 9 * (3 * n ^ 4 + n ^ 6) * (1 + 2 * n ^ 2)) * t ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left (hu y)
      (show 0 ≤ 12 * n ^ 6 * t ^ 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left ha
      (show 0 ≤ 1944 * n ^ 5 * (5 * n ^ 5 + n ^ 6) * t ^ 4 by positivity)
    have h4 := mul_le_mul_of_nonneg_left ht4
      (show 0 ≤ 1944 * n ^ 5 * (5 * n ^ 5 + n ^ 6) * L * u ^ 2 by positivity)
    dsimp only [Cs]
    nlinarith only [hh, h1, h2, h3, h4]
  have her : V * er ≤ Cr * t ^ 2 * u ^ 2 := by
    have hv : er ≤ ∑ a, (‖toFrameH1 g X 2 (R a)‖ ^ 2 +
        ‖toFrameH1 g X 0 (s a)‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro a _
      simp only [toFrameH1_norm_sq]
      linarith [formDerivativeEnergy_nonneg g X (R a), formDerivativeEnergy_nonneg g X (s a)]
    have hr := coframeResidual_norm_sq_le g X hframe horth D hD ht hT
      P b hP0 hP hsmall hprojection α hα
    change _ ≤ Cr * t ^ 2 * e at hr
    have hh := mul_le_mul_of_nonneg_left (hv.trans hr) hV
    have hhe := mul_le_mul_of_nonneg_left he (mul_nonneg hCr (sq_nonneg t))
    nlinarith only [hh, hhe]
  let ν := riemannianVolumeMeasure I M g
  let : Nonempty M := ⟨x⟩
  let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hvol : ν.real Set.univ ≠ 0 := measureReal_univ_ne_zero
  have hVp : 0 < V := inv_pos.mpr (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hvol))
  have h := sqrt_coupled_norm_sq_le_of_source_bound g D X hframe horth hD R s
    (show 0 ≤ Cs * t ^ 2 * u ^ 2 by positivity) V hVp
    (fun y => (hT y).trans ht1) hF hS hκ hsob x
  change Real.sqrt (∑ a, ((normalizedMetric g 2).inner x (R a x) (R a x) +
    (normalizedMetric g 0).inner x (s a x) (s a x))) ≤
      K * Real.sqrt (V * (Cs * t ^ 2 * u ^ 2 * ν.real Set.univ + er)) at h
  have heq : V * (Cs * t ^ 2 * u ^ 2 * ν.real Set.univ + er) =
      Cs * t ^ 2 * u ^ 2 + V * er := by
    rw [mul_add]
    congr 1
    calc
      V * (Cs * t ^ 2 * u ^ 2 * ν.real Set.univ) =
          (ν.real Set.univ)⁻¹ * ν.real Set.univ * (Cs * t ^ 2 * u ^ 2) := by
        dsimp only [V, ν]; ring
      _ = _ := by rw [inv_mul_cancel₀ hvol, one_mul]
  rw [heq] at h
  have hsq : (∑ a, ((normalizedMetric g 2).inner x (R a x) (R a x) +
    (normalizedMetric g 0).inner x (s a x) (s a x))) ≤
      K ^ 2 * (Cs * t ^ 2 * u ^ 2 + V * er) := by
    have hnon : 0 ≤ ∑ a, ((normalizedMetric g 2).inner x (R a x) (R a x) +
      (normalizedMetric g 0).inner x (s a x) (s a x)) := Finset.sum_nonneg fun a _ =>
        add_nonneg (normalizedMetric_inner_self_nonneg g 2 x _)
          (normalizedMetric_inner_self_nonneg g 0 x _)
    have her0 : 0 ≤ er := Finset.sum_nonneg fun a _ => add_nonneg
      (l2Pairing_self_nonneg g _) (l2Pairing_self_nonneg g _)
    have hn2 : 0 ≤ Cs * t ^ 2 * u ^ 2 + V * er := by positivity
    have hh := sq_le_sq₀ (Real.sqrt_nonneg
      (∑ a, ((normalizedMetric g 2).inner x (R a x) (R a x) +
        (normalizedMetric g 0).inner x (s a x) (s a x)))) (show 0 ≤ K *
      Real.sqrt (Cs * t ^ 2 * u ^ 2 + V * er) by dsimp only [K]; positivity)
    have hh' := hh.mpr h
    simpa only [mul_pow, Real.sq_sqrt hnon, Real.sq_sqrt hn2] using hh'
  have hm := mul_le_mul_of_nonneg_left her (sq_nonneg K)
  nlinarith only [hsq, hm]
end DifferentialGeometry.Geometry.Hodge.Frame
