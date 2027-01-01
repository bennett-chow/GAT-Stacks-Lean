/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameResidualSupremum
import RicciFlow.Geometry.Hodge.FrameCorrectorPointwise

/-! # The actual stationary corrector with both uniform pointwise estimates

Scalar variance and Sobolev bounds, torsion smallness, and actual torsion
fluctuation produce the unique smooth mean-zero stationary coframe corrector.
The same corrector satisfies both estimates required for the geometric gauge
step, including its genuine preprojection residual. All constants are explicit
functions of frame dimension and the scalar analytic constants. No source,
solution supremum, curvature derivative, future iterate or limit is assumed.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual scalar analytic control produces the unique stationary coframe correction
and both pointwise bounds needed for the geometric gauge step. -/
theorem existsUnique_coframeCorrection_pointwise
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : ∀ i x, D (X i) x = 0) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (ht1 : t ≤ 1)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f ^ 2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f) ^ 2)
    (hsmall : 9 * (3 * (Fintype.card ι : ℝ) ^ 4 +
      (Fintype.card ι : ℝ) ^ 6) * t ^ 2 * P ≤ 1 / 2)
    (hprojection : 36 * (5 * (Fintype.card ι : ℝ) ^ 5 + (Fintype.card ι : ℝ) ^ 6) * t ^ 2 *
      (8 * (P + 1)) ≤ 1 / 2)
    (hB : ∀ x, ∑ a, (normalizedMetric g 2).inner x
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
    let Ar := (8 / 3 : ℝ) * (1926 * n ^ 6 + 315 * n ^ 5 + 80 * n + 41)
    let C := max 1 (S * (1 + Ar))
    let Kr := Real.exp (Real.log C / (2 * (1 - κ⁻¹)) +
      2 * Real.log κ * (κ⁻¹ / (1 - κ⁻¹) ^ 2))
    let R₀ := Kr ^ 2 * (Cs + Cr)
    let q := 36 * (5 * n ^ 5 + n ^ 6)
    let H := 3 * (R₀ + q * L) + 3 + 4 * n ^ 2
    let Aa := (8 / 3 : ℝ) * ((40 * n + 1) + (27 / 4) * n ^ 4 * (42 * n + 5) + 9 * n ^ 6)
    let Ca := max 1 (S * (1 + Aa))
    let Ka := Real.exp (Real.log Ca / (2 * (1 - κ⁻¹)) +
      2 * Real.log κ * (κ⁻¹ / (1 - κ⁻¹) ^ 2))
    ∃! α : ι → smoothMeanZeroFrameForms g X hframe horth 1,
      And (∀ a (β : smoothMeanZeroFrameForms g X hframe horth 1),
        l2Pairing g 2 (frameMeanComplement g X hframe horth 2
          (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + (α a).val)))
          (frameMeanComplement g X hframe horth 2 (exteriorDerivative β.val)) +
        l2Pairing g 0 (codifferential g (coefficientRepresenter g X 1 (fun _ => a) + (α a).val))
          (codifferential g β.val) = 0)
      (And (∀ x, Real.sqrt (∑ a, (normalizedMetric g 1).inner x ((α a).val x) ((α a).val x)) ≤
          (Ka * Real.sqrt (H + L)) * u)
        (∀ x,
          let ρ := fun a => frameMeanComplement g X hframe horth 2
              (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + (α a).val)) +
            frameMeanProjection g X hframe horth 2
              (toFormL2 g 2 (exteriorDerivative (α a).val))
          Real.sqrt (2 * ∑ a, (normalizedMetric g 2).inner x (ρ a x) (ρ a x)) ≤
            (2 * Real.sqrt (R₀ + q * L)) * t * u)) := by
  intro n L Cs Cr Ar C Kr R₀ q H Aa Ca Ka
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hCs : 0 ≤ Cs := by dsimp only [Cs]; positivity
  have hCr : 0 ≤ Cr := by dsimp only [Cr]; positivity
  have hR₀ : 0 ≤ R₀ := mul_nonneg (sq_nonneg Kr) (add_nonneg hCs hCr)
  obtain ⟨α, hα, huniq⟩ := existsUnique_coframeCorrection g X hframe horth D hD ht hT
    P b hP0 hP hsmall hprojection
  have hl2 := coframeCorrection_average_l2_le g X hframe horth D hD ht hT
    P b hP0 hP hsmall hprojection α hα hB
  have hr := coframeResidual_pointwise_norm_sq_le g X hframe horth D hD ht hT
    P b hP0 hP hsmall hprojection α hα ht1 hB hS hκ hsob
  have hb := coframeCorrection_pointwise_of_coupled_bound g D X hframe horth hD
    (fun a => (α a).val) ht hu ht1 hL hR₀ hT hB hl2 hr hS hκ hsob
  refine ⟨α, ⟨hα, (fun x => (hb x).1), (fun x => (hb x).2)⟩, ?_⟩
  intro β hβ
  exact huniq β hβ.1

end DifferentialGeometry.Geometry.Hodge.Frame
