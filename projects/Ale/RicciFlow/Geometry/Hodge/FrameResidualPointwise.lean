/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameResidualEnergy
import RicciFlow.Geometry.Hodge.FrameProjectionPointwise
import RicciFlow.Geometry.Hodge.FrameOperatorNorm
/-!
# Pointwise finite-mode sources in the actual projected residual equation

The retained Euler multiplier is the genuine constant-mode projection, so its
L2 estimate gives its exact volume-normalized pointwise bound. The actual
ordinary derivative of Pi2 d alpha is bounded using genuine parallelness of
the projection, the torsion comparison for d, and the proved Pi d estimate.

These bounds keep the original normalized form metric and every volume
factor. They do not discard the multiplier or differentiate torsion. Scalar
variance, Sobolev control and a pointwise solution bound are not inputs.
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
include D hD ht hT in
/-- The actual retained Euler multiplier has a pointwise bound from residual L2 energy. -/
theorem projectedHodge_pointwise_le_torsion
    (η : DifferentialForm I M 1)
    (hη : ∀ β : smoothMeanZeroFrameForms g X hframe horth 1,
      l2Pairing g 2 (frameMeanComplement g X hframe horth 2 (exteriorDerivative η))
        (frameMeanComplement g X hframe horth 2 (exteriorDerivative β.val)) +
      l2Pairing g 0 (codifferential g η) (codifferential g β.val) = 0) (x : M) :
    let R := frameMeanComplement g X hframe horth 2 (exteriorDerivative η)
    let s := codifferential g η
    let p := codifferential g R + exteriorDerivative s
    (normalizedMetric g 1).inner x (p x) (p x) ≤
      9 * (3 * (Fintype.card ι : ℝ) ^ 4 + (Fintype.card ι : ℝ) ^ 6) * t ^ 2 *
      ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ *
        (l2Pairing g 2 R R + l2Pairing g 0 s s) := by
  intro R s p
  have he : p = frameMeanProjection g X hframe horth 1 (toFormL2 g 1 p) :=
    projectedHodge_eq_meanProjection g X hframe horth η hη
  have hp : (normalizedMetric g 1).inner x (p x) (p x) =
      ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ * l2Pairing g 1 p p := by
    calc
      _ = (normalizedMetric g 1).inner x
          (frameMeanProjection g X hframe horth 1 (toFormL2 g 1 p) x)
          (frameMeanProjection g X hframe horth 1 (toFormL2 g 1 p) x) :=
        congrArg (fun z : DifferentialForm I M 1 => (normalizedMetric g 1).inner x (z x) (z x)) he
      _ = _ := by
        rw [normalizedMetric_frameMeanProjection_self_eq g X hframe horth,
          ← toFormL2_frameMeanProjection, ← he, toFormL2_norm_sq]
  rw [hp]
  have h := mul_le_mul_of_nonneg_left
    (projectedHodge_l2_le_torsion g X hframe horth D hD ht hT η hη)
    (inv_nonneg.mpr (show 0 ≤ (riemannianVolumeMeasure I M g).real Set.univ from
      ENNReal.toReal_nonneg))
  exact h.trans_eq (by ring)

include D hD ht hT in
/-- The actual derivative of a projected exterior derivative is a torsion-squared source. -/
theorem exteriorDerivative_meanProjection_d_pointwise_le
    (α : DifferentialForm I M 1) (x : M) :
    let c := frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (exteriorDerivative α))
    let n := (Fintype.card ι : ℝ)
    (normalizedMetric g 3).inner x (exteriorDerivative c x) (exteriorDerivative c x) ≤
      972 * n ^ 5 * (5 * n ^ 5 + n ^ 6) * t ^ 4 *
        ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ * l2Pairing g 1 α α := by
  intro c n
  have hc : D.alternating 2 c x = 0 :=
    alternating_frameMeanProjection_eq_zero g X hframe horth D hD _ x
  have hd := normalizedMetric_exteriorDerivative_sub_uncurryFin_le
    g D X hframe horth hD c x
  have hz : ContinuousAlternatingMap.uncurryFin (D.alternating 2 c x) = 0 := by
    rw [hc]
    exact map_zero ContinuousAlternatingMap.uncurryFinCLM
  rw [hz, sub_zero] at hd
  norm_num only at hd
  change (normalizedMetric g 3).inner x (exteriorDerivative c x) (exteriorDerivative c x) ≤
    27 * n ^ 5 * orderedTorsionNorm g D X x ^ 2 * (normalizedMetric g 2).inner x (c x) (c x) at hd
  have htn : orderedTorsionNorm g D X x ^ 2 ≤ t ^ 2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) ht).2 (hT x)
  have htn' := mul_le_mul_of_nonneg_left htn
    (show 0 ≤ 27 * n ^ 5 * (normalizedMetric g 2).inner x (c x) (c x) by
      have hn : 0 ≤ n := Nat.cast_nonneg _
      have hn' := normalizedMetric_inner_self_nonneg g 2 x (c x)
      positivity)
  have hp : (normalizedMetric g 2).inner x (c x) (c x) ≤
      36 * (5 * n ^ 5 + n ^ 6) * t ^ 2 *
        ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ * l2Pairing g 1 α α := by
    rw [normalizedMetric_frameMeanProjection_self_eq g X hframe horth]
    have h := frameMeanProjectionL2_exteriorDerivative_norm_sq_le
      g X hframe horth D hD ht hT α
    rw [toFormL2_norm_sq] at h
    have h' := mul_le_mul_of_nonneg_left h
      (inv_nonneg.mpr (show 0 ≤ (riemannianVolumeMeasure I M g).real Set.univ from
        ENNReal.toReal_nonneg))
    convert h' using 1; dsimp only [n]; ring
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ 27 * n ^ 5 * t ^ 2 by
    have hn : 0 ≤ n := Nat.cast_nonneg _
    positivity)
  nlinarith
end DifferentialGeometry.Geometry.Hodge.Frame
