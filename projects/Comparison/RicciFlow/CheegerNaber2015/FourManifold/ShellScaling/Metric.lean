/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellScaling.Cartesian

/-! Relative intrinsic bilinear distortion is invariant under a change of length unit. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]

private theorem scale_bilinear_error {s a b U W ε : ℝ} (hs : 0 < s)
    (h : |a - s ^ 2 * b| ≤ ε * Real.sqrt (s ^ 2 * U) * Real.sqrt (s ^ 2 * W)) :
    |s⁻¹^2*a - b| ≤ ε * Real.sqrt U * Real.sqrt W := by
  rw [Real.sqrt_mul (sq_nonneg s),Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs.le] at h
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hs)).mp
  have he : s^2*|s⁻¹^2*a - b| = |a-s^2*b| := by
    rw [← abs_of_nonneg (sq_nonneg s),← abs_mul]
    congr 1
    rw [abs_of_nonneg (sq_nonneg s),mul_sub]; field_simp
  rw [he]
  exact h.trans_eq (by ring)

theorem IsRoundShellMetricApproximation.rescaled {Q : RoundSphereQuotient V 3}
    {g : SmoothRiemannianMetric (𝓡 4) M}
    {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}
    {s ε : ℝ} (hs : 0 < s) (h : IsRoundShellMetricApproximation Q g e ε) :
    IsRoundShellMetricApproximation Q (scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g)
      (rescaledRoundShellMap Q e hs) ε := by
  intro z hz u v
  let A := roundShellDilation Q s hs
  let q := smoothConeMetric Q.gQuot
  have hz' : A z ∈ e.source := hz.2
  let D := mfderiv J J A z
  let L := mfderiv J (𝓡 4) e (A z)
  have hd := mfderiv_comp z (e.mdifferentiableAt (by simp) hz')
    (A.contMDiff.mdifferentiableAt (by simp))
  have hg (b w : TangentSpace J z) :
      q.inner (A z) (D b) (D w) = s^2*q.inner z b w := inner_roundShellDilation Q hs z b w
  have hin := h (A z) hz' (D u) (D v)
  change |g.inner (e (A z)) (L (D u)) (L (D v)) - q.inner (A z) (D u) (D v)| ≤
    ε * Real.sqrt (q.inner (A z) (D u) (D u)) * Real.sqrt (q.inner (A z) (D v) (D v)) at hin
  rw [hg,hg,hg] at hin
  change |(scaleMetric _ _ g).inner (e (A z)) (mfderiv J (𝓡 4) (e ∘ A) z u)
    (mfderiv J (𝓡 4) (e ∘ A) z v) - _| ≤ _
  rw [hd,scaleMetric_inner]
  exact scale_bilinear_error hs hin

end DifferentialGeometry.FourManifold
