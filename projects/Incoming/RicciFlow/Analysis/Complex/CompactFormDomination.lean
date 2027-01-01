/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent
import RicciFlow.Analysis.Complex.CanonicalHermitianMetric
import RicciFlow.Analysis.Complex.PositiveReal11Metric
import DifferentialGeometry.Geometry.Metric.RiemannianMetricTensor
import DifferentialGeometry.Geometry.Metric.Tensor.CompactBounds
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-!
# Compact domination of actual smooth two-forms

Smoothness and compactness produce the constant. The tensor conversion
preserves the original ordered two-form evaluations on the actual tangent fibres.
-/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
namespace ComplexManifold.CompactFormDomination
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open PotentialCurrent

universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

private def twoFormTensor (R : Form E M 2) :
    Tensor0SField (I := 𝓘(ℝ, E)) (M := M) ∞ 2 := by
  refine ⟨fun x => (((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap.comp
    (R.toBilinear x)).uncurryLeft), ?_⟩
  have h := joint_to02 (I := 𝓘(ℝ, E)) (M := M) (S := (univ : Set ℝ))
    (fun p => R.toBilinear p.1)
    ((R.contMDiff_toBilinear.comp contMDiff_fst).contMDiffOn)
  rw [univ_prod_univ, contMDiffOn_univ] at h
  exact h.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))

private theorem twoFormTensor_apply (R : Form E M 2) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) : twoFormTensor R x ![v, w] = R x ![v, w] := by
  change R.toBilinear x v w = R x ![v, w]
  exact R.toBilinear_apply x v w

variable [CompactSpace M]

/-- A uniform bound for the actual two-form on arbitrary native tangent vectors. -/
theorem exists_uniform_twoForm_bound (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (R : Form E M 2) :
    ∃ C : ℝ, And (0 < C) (∀ x (v w : TangentSpace 𝓘(ℝ, E) x),
      |R x ![v, w]| ≤ C * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) := by
  obtain ⟨C, hC, hb⟩ := Geometry.Tensor.exists_pos_bound_norm_on_compact g
    (twoFormTensor R) (K := univ) isCompact_univ
  refine ⟨C, hC, fun x v w => ?_⟩
  have h := abs_apply_le_norm0S g x 2 (twoFormTensor R x) ![v, w]
  rw [twoFormTensor_apply] at h
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb x (mem_univ x))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- Two-sided domination by the actual Hermitian fundamental form, with a
constant derived from compactness rather than assumed as curvature data. -/
theorem exists_uniform_real11_domination (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (R : Form E M 2) (hR : ∀ x v w, R x ![J x v, J x w] = R x ![v, w]) :
    ∃ C : ℝ, And (0 < C)
      (And (IsSemipositive11 (C • canonicalFundamentalForm g + R))
        (IsSemipositive11 (C • canonicalFundamentalForm g - R))) := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_twoForm_bound g R
  have hdiag (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
      |R x ![v, J x v]| ≤ C * g.inner x v v := by
    have h := hb x v (J x v)
    rw [hg, mul_assoc, Real.mul_self_sqrt (metric_inner_self_nonneg g x v)] at h
    exact h
  have hω (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
      canonicalFundamentalForm g x ![J x v, J x w] =
        canonicalFundamentalForm g x ![v, w] := by
    simp only [canonicalFundamentalForm_apply g hg]
    exact hg x (J x v) w
  refine ⟨C, hC, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x v w
    change C * canonicalFundamentalForm g x ![J x v, J x w] + R x ![J x v, J x w] =
      C * canonicalFundamentalForm g x ![v, w] + R x ![v, w]
    rw [hω, hR]
  · intro x v
    change 0 ≤ C * canonicalFundamentalForm g x ![v, J x v] + R x ![v, J x v]
    rw [canonicalFundamentalForm_apply g hg, hg]
    linarith [(abs_le.mp (hdiag x v)).1]
  · intro x v w
    simp only [sub_eq_add_neg]
    change C * canonicalFundamentalForm g x ![J x v, J x w] + (-1 : ℝ) * R x ![J x v, J x w] =
      C * canonicalFundamentalForm g x ![v, w] + (-1 : ℝ) * R x ![v, w]
    rw [hω, hR]
  · intro x v
    simp only [sub_eq_add_neg]
    change 0 ≤ C * canonicalFundamentalForm g x ![v, J x v] + (-1 : ℝ) * R x ![v, J x v]
    rw [canonicalFundamentalForm_apply g hg, hg]
    linarith [(abs_le.mp (hdiag x v)).2]

end ComplexManifold.CompactFormDomination
