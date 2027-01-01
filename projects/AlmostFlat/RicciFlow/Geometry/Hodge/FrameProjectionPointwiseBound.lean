/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameProjectionPointwise
import RicciFlow.Geometry.Hodge.FrameProjectionBounds

/-! # Actual finite-family pointwise bound for the projected exterior derivative

The genuine constant-mode projection converts its L2 estimate into a pointwise
estimate with exactly one inverse volume factor. The bound is summed over any
finite family and applies in every degree, without a positive dimension or
connectedness assumption. It is a finite-mode estimate, not a general L2 to
pointwise estimate for differential forms.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] {ι σ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- The actual parallel projection of exterior derivatives is pointwise torsion-small,
with the original total L2 norm and exact volume normalization. -/
theorem sum_meanProjection_d_pointwise_le
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    {k : ℕ} (α : σ → DifferentialForm I M k) (x : M) :
    let c := fun a => frameMeanProjection g X hframe horth (k + 1)
      (toFormL2 g (k + 1) (exteriorDerivative (α a)))
    ∑ a, (normalizedMetric g (k + 1)).inner x (c a x) (c a x) ≤
      (9 * (k + 1 : ℝ) ^ 2 * ((2 * k + 3) * (Fintype.card ι : ℝ) ^ (k + 4) +
        (Fintype.card ι : ℝ) ^ 6)) * t ^ 2 *
        ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ * ∑ a, l2Pairing g k (α a) (α a) := by
  intro c
  let q : ℝ := 9 * (k + 1 : ℝ) ^ 2 * ((2 * k + 3) *
    (Fintype.card ι : ℝ) ^ (k + 4) + (Fintype.card ι : ℝ) ^ 6)
  have hp (a : σ) : (normalizedMetric g (k + 1)).inner x (c a x) (c a x) ≤
      q * t ^ 2 * ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ *
        l2Pairing g k (α a) (α a) := by
    rw [normalizedMetric_frameMeanProjection_self_eq g X hframe horth]
    have h := frameMeanProjectionL2_exteriorDerivative_norm_sq_le
      g X hframe horth D hD ht hT (α a)
    rw [toFormL2_norm_sq] at h
    have hm := mul_le_mul_of_nonneg_left h
      (inv_nonneg.mpr (show 0 ≤ (riemannianVolumeMeasure I M g).real Set.univ from
        ENNReal.toReal_nonneg))
    exact hm.trans_eq (by dsimp only [q]; ring)
  exact (Finset.sum_le_sum (s := Finset.univ) (fun a _ => hp a)).trans_eq
    (Finset.mul_sum ..).symm

end DifferentialGeometry.Geometry.Hodge.Frame
