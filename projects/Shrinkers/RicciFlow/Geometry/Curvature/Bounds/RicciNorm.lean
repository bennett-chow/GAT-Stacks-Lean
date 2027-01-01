/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Curvature.Bounds.RiemannTensorOperator
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.LengthBound
import DifferentialGeometry.Geometry.Comparison.Variation.PerpendicularFrame.Basic

/-!
# Ricci quadratic bound from the full Riemann tensor norm

Trace the actual Riemann curvature operator over the orthogonal complement of a
nonzero tangent vector. Each of the n-1 terms is bounded by the tensor norm times
the squared length of the vector. The zero vector is handled separately, so the
statement also includes zero-dimensional manifolds without a dimension hypothesis.

The square root is essential: `normSq0S` is the squared norm of the actual covariant
Riemann tensor in this same metric.
-/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Pointwise conversion from the full Riemann tensor norm to a Ricci quadratic bound.
The factor n-1 counts the orthogonal complement of the chosen direction.
This form supplies the curvature-to-Ricci conversion used in distance estimates. -/
theorem abs_ricciTensor_le_pred_mul_rmNorm
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    |ricciTensor (I := I) g x v v| ≤
      ((Module.finrank ℝ E : ℝ) - 1) *
        Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) * g.inner x v v := by
  classical
  by_cases hv : v = 0
  · subst v
    simp
  let : Nontrivial E := ⟨⟨v, 0, hv⟩⟩
  let : NeZero (Module.finrank ℝ E) := ⟨(Module.finrank_pos (R := ℝ) (M := E)).ne'⟩
  have hvpos := g.pos x v hv
  obtain ⟨e, hON, hperp⟩ := exists_perp_pos g x v hvpos
  rw [← ricci_eq_sum_perp g x v hvpos e hON hperp]
  have hbound (i : Fin (Module.finrank ℝ E - 1)) :
      |g.inner x (riemannOp (LeviCivita g) x (e i) v v) (e i)| ≤
        Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) * g.inner x v v := by
    have hei : g.inner x (e i) (e i) = 1 := by simpa only [ite_true] using hON i i
    have h :=
      DifferentialGeometry.SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x
      (riemannOp (LeviCivita g) x (e i) v v) (e i)
    rw [hei, Real.sqrt_one, mul_one] at h
    have hR := sqrt_inner_riemannOp_le g x (e i) v v
    rw [hei, Real.sqrt_one, mul_one] at hR
    rw [mul_assoc, Real.mul_self_sqrt hvpos.le] at hR
    exact h.trans hR
  calc
    _ ≤ ∑ i, |g.inner x (riemannOp (LeviCivita g) x (e i) v v) (e i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E - 1),
        Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) * g.inner x v v :=
      Finset.sum_le_sum (fun i _ => hbound i)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))), Nat.cast_one]
      ring

/-- An upper full-curvature norm bound controls the actual Ricci quadratic form. -/
theorem ricciTensor_le_pred_mul_of_rmNorm_le [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) {K : ℝ}
    (hR : Real.sqrt (normSq0S (I := I) g x 4 (metricRm04At (I := I) g x)) ≤ K) :
    ricciTensor (I := I) g x v v ≤
      ((Module.finrank ℝ E : ℝ) - 1) * K * g.inner x v v := by
  have hn : (1 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hv : 0 ≤ g.inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g.pos x v hv).le
  exact (le_abs_self _).trans ((abs_ricciTensor_le_pred_mul_rmNorm g x v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hn)) hv))

/-- The squared-tensor-norm interface is converted before the Ricci contraction. -/
theorem ricciTensor_le_pred_mul_of_normSq_rm_le [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) {K : ℝ}
    (hK : 0 ≤ K) (hR : normSq0S (I := I) g x 4 (metricRm04At (I := I) g x) ≤ K ^ 2) :
    ricciTensor (I := I) g x v v ≤
      ((Module.finrank ℝ E : ℝ) - 1) * K * g.inner x v v := by
  apply ricciTensor_le_pred_mul_of_rmNorm_le g x v
  simpa only [Real.sqrt_sq hK] using Real.sqrt_le_sqrt hR

end RicciFlow.Geometry.Curvature
