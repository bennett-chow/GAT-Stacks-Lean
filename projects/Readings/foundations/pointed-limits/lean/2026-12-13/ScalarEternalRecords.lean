/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.WarpedProduct
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.TraceCorollaries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The scalar mark in an eternal singularity model

The weighted scalar estimate feeds the trace Harnack inequality. A periodic
warped metric separates the scalar and full tensor norm maxima on one slice.
The last elementary system is the three-dimensional equality calculation
in Hamilton's eternal-solutions theorem. -/

noncomputable section
set_option autoImplicit false

namespace RicciFlow.ScalarEternalRecords

open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open Set
open scoped Manifold ContDiff

/-- A weighted scalar record gives simultaneous control of scalar and full
curvature on every compact time window, with the same mark and scale. -/
theorem scalar_record_window {A N K U t Q L w : ℝ}
    (hQ : 0 < Q) (hL : L = (U - t) * Q) (hw : w < L)
    (hweighted : (U - (t + w / Q)) * A ≤ L)
    (hpin : N ≤ (1 + Real.sqrt 6) * max (Real.exp 4 * K) A) :
    A / Q ≤ L / (L - w) ∧
      N / Q ≤ (1 + Real.sqrt 6) * max (Real.exp 4 * K / Q) (L / (L - w)) := by
  have htime : (U - (t + w / Q)) * Q = L - w := by rw [hL]; field_simp; ring
  have hscalar : A / Q ≤ L / (L - w) := by
    apply (le_div_iff₀ (sub_pos.mpr hw)).mpr
    rw [← htime]
    convert hweighted using 1
    field_simp
  refine ⟨hscalar, ?_⟩
  calc
    N / Q ≤ (1 + Real.sqrt 6) * max (Real.exp 4 * K) A / Q :=
      div_le_div_of_nonneg_right hpin hQ.le
    _ = (1 + Real.sqrt 6) * max (Real.exp 4 * K / Q) (A / Q) := by
      rw [mul_div_assoc, max_div_div_right hQ.le]
    _ ≤ _ := by gcongr
-- End of scalar_record_window

section Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]

/-- On an actual ancient solution the trace Harnack inequality forces the
scalar at its maximizing point to keep that value at later regular times. -/
theorem scalar_maximum_persists {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hcomplete : ∀ t ∈ D.regular, RiemannianMetricComplete (I := I) (S.base.metric t))
    (hcurv : ∀ a b : ℝ, Icc a b ⊆ D.regular → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.regular, ∀ x : M, metricAlgebraicCurvatureTensorAt
      (S.base.metric t) x ∈ algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {a b : ℝ} (hab : a ≤ b) (hregular : Iic b ⊆ D.regular) (p : M)
    (hmax : ∀ t ∈ Icc a b, ∀ x : M, S.scalar t x ≤ S.scalar a p) :
    S.scalar b p = S.scalar a p := by
  have hmono := hamilton_ancient_scalar_monotoneOn (I := I) S hS hcomplete hcurv hR
    (a := a) hregular p
  exact le_antisymm (hmax b ⟨hab, le_rfl⟩ p) (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
-- End of scalar_maximum_persists

end Flow

/-- Positive radius on the circle, parameterized by arclength modulo 2π. -/
def radius (s : ℝ) : ℝ := 3 / 2 + Real.cos s / 4

private theorem radius_deriv (s : ℝ) : HasDerivAt radius (-Real.sin s / 4) s := by
  change HasDerivAt (fun u : ℝ => (3 : ℝ) / 2 + Real.cos u / 4) _ s
  exact ((Real.hasDerivAt_cos s).div_const 4).const_add ((3 : ℝ) / 2)

private theorem radius_second (s : ℝ) :
    deriv (deriv radius) s = -Real.cos s / 4 := by
  have h : deriv radius = fun u => -Real.sin u / 4 := funext fun u => (radius_deriv u).deriv
  rw [h]
  exact ((Real.hasDerivAt_sin s).neg.div_const 4).deriv

/-- Scalar trace and full tensor norm squared of the three warped plane curvatures. -/
def scalarProfile (s : ℝ) : ℝ :=
  2 * (2 * warpedRadialCurvature (radius s) (deriv (deriv radius) s) +
    warpedTangentialCurvature (radius s) (deriv radius s))

def normProfileSq (s : ℝ) : ℝ :=
  4 * (2 * (warpedRadialCurvature (radius s) (deriv (deriv radius) s)) ^ 2 +
    (warpedTangentialCurvature (radius s) (deriv radius s)) ^ 2)

/-- The scalar trace of the three warped coefficients as a rational function
of the geometric radius, computed from its actual first two derivatives. -/
theorem scalar_warped_profile (s : ℝ) :
    scalarProfile s = 2 * (3 - 6 / radius s + (51 / 16) / (radius s) ^ 2) := by
  have hy : 0 < radius s := by unfold radius; linarith [Real.neg_one_le_cos s]
  rw [scalarProfile, (radius_deriv s).deriv, radius_second, warpedRadialCurvature,
    warpedTangentialCurvature]
  field_simp [ne_of_gt hy]
  unfold radius
  nlinarith [Real.sin_sq_add_cos_sq s]
-- End of scalar_warped_profile

private theorem scalar_wide_strict {y : ℝ} (hlo : 5 / 4 ≤ y) (hhi : y < 7 / 4) :
    2 * (3 - 6 / y + (51 / 16) / y ^ 2) < 60 / 49 := by
  have hy : 0 < y := by linarith
  have hprod : 0 < (7 - 4 * y) * (468 * y - 357) :=
    mul_pos (by linarith) (by linarith)
  field_simp [ne_of_gt hy]
  nlinarith

/-- Any spatial scalar maximizer of this periodic metric is on its widest
orbit; the narrow orbit has strictly larger full tensor norm than every
scalar maximizer. -/
theorem scalar_and_norm_marks_separate (s : ℝ) (hmax : ∀ u, scalarProfile u ≤ scalarProfile s) :
    radius s = 7 / 4 ∧ normProfileSq s < normProfileSq Real.pi := by
  have hlow : 5 / 4 ≤ radius s := by unfold radius; linarith [Real.neg_one_le_cos s]
  have hhigh : radius s ≤ 7 / 4 := by unfold radius; linarith [Real.cos_le_one s]
  have hwide : radius s = 7 / 4 := by
    by_contra h
    have hw := scalar_wide_strict hlow (lt_of_le_of_ne hhigh h)
    have hzero := hmax 0
    rw [scalar_warped_profile, scalar_warped_profile] at hzero
    norm_num [radius] at hzero ⊢
    exact (not_lt_of_ge hzero) hw
  have hcos : Real.cos s = 1 := by unfold radius at hwide; linarith
  have hsin : Real.sin s = 0 := by nlinarith [Real.sin_sq_add_cos_sq s]
  refine ⟨hwide, ?_⟩
  norm_num [normProfileSq, (radius_deriv _).deriv, radius_second, warpedRadialCurvature,
    warpedTangentialCurvature, hwide, hcos, hsin, radius]
-- End of scalar_and_norm_marks_separate

/-- Positive sectional curvatures kill the residual symmetric tensor in its
orthonormal eigenframe. This is Hamilton's dimension-three determinant step. -/
theorem residual_tensor_eigenvalues {a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : a * y + b * z = 0) (h₂ : a * x + c * z = 0) (h₃ : b * x + c * y = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hxy : 2 * (b * c) * z = 0 := by
    linear_combination c * h₁ + b * h₂ - a * h₃
  have hz : z = 0 := (mul_eq_zero.mp hxy).resolve_left (by positivity)
  subst z
  simp only [mul_zero, add_zero] at h₁ h₂
  exact ⟨(mul_eq_zero.mp h₂).resolve_left ha.ne', (mul_eq_zero.mp h₁).resolve_left ha.ne', rfl⟩
-- End of residual_tensor_eigenvalues

end RicciFlow.ScalarEternalRecords
