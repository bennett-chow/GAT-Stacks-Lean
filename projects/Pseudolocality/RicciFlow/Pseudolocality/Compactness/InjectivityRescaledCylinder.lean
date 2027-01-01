/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Contradiction.RescaledCylinder
import RicciFlow.Geometry.Exponential.Scaling

/-! # The actual second parabolic rescaling in the collapsing branch -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry RicciFlow.Geometry.Flow
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Pseudolocality.Compactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A radius at most one gives a second parabolic rescaling on the same closed
backward slab. The exact terminal ball grows by the inverse radius and its
curvature bound falls by the radius squared. -/
theorem inverse_square_rescaled_cylinder
    (g : ℝ → SmoothRiemannianMetric I M) {τ r K R : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (p : M)
    (hg : IsRicciFlowOn g (Icc (-τ) 0))
    (hcomplete : ∀ t ∈ Icc (-τ) 0, RiemannianMetricComplete (g t))
    (hcurv : ∀ x ∈ riemannianClosedBallOf (g 0) p R,
      ∀ t ∈ Icc (-τ) 0, curvatureNorm (g t) x ≤ K) :
    let q := (r ^ 2)⁻¹
    let hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hr)
    let ĝ := rescaledMetricFamily g q hq 0
    IsRicciFlowOn ĝ (Icc (-τ) 0) ∧
      (∀ t ∈ Icc (-τ) 0, RiemannianMetricComplete (ĝ t)) ∧
      riemannianClosedBallOf (ĝ 0) p (R / r) = riemannianClosedBallOf (g 0) p R ∧
      (∀ x ∈ riemannianClosedBallOf (ĝ 0) p (R / r),
        ∀ t ∈ Icc (-τ) 0, curvatureNorm (ĝ t) x ≤ K * r ^ 2) ∧
      (∀ x, curvatureNorm (ĝ 0) x = r ^ 2 * curvatureNorm (g 0) x) := by
  let q := (r ^ 2)⁻¹
  have hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hr)
  let ĝ := rescaledMetricFamily g q hq 0
  have htime (t : ℝ) (ht : t ∈ Icc (-τ) 0) : 0 + t / q ∈ Icc (-τ) 0 := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hprod : t ≤ t * r ^ 2 := by
      nlinarith [mul_nonneg (neg_nonneg.mpr ht.2) (sub_nonneg.mpr hr2)]
    simp only [q, div_inv_eq_mul, zero_add]
    exact ⟨ht.1.trans hprod, mul_nonpos_of_nonpos_of_nonneg ht.2 (sq_nonneg r)⟩
  have hball : riemannianClosedBallOf (ĝ 0) p (R / r) =
      riemannianClosedBallOf (g 0) p R := by
    have h := riemannianClosedBallOf_scaleMetric q hq (g 0) p R
    simpa only [ĝ, rescaledMetricFamily, zero_div, zero_add, q,
      Real.sqrt_inv, Real.sqrt_sq hr.le, div_eq_mul_inv, mul_comm, mul_zero, zero_mul] using h
  refine ⟨(hg.parabolic q hq 0).mono (fun t ht => htime t ht),
    fun t ht => (hcomplete _ (htime t ht)).scaleMetric q hq, hball, ?_, ?_⟩
  · intro x hx t ht
    rw [hball] at hx
    change Real.sqrt _ ≤ K * r ^ 2
    dsimp only [ĝ, rescaledMetricFamily]
    rw [RicciFlow.Geometry.Curvature.rmNorm_scaleMetric]
    change q⁻¹ * curvatureNorm (g (0 + t / q)) x ≤ K * r ^ 2
    simpa only [q, inv_inv, mul_comm] using
      mul_le_mul_of_nonneg_left (hcurv x hx _ (htime t ht)) (sq_nonneg r)
  · intro x
    change Real.sqrt _ = _
    dsimp only [ĝ, rescaledMetricFamily]
    rw [RicciFlow.Geometry.Curvature.rmNorm_scaleMetric]
    simp only [inv_inv, zero_div, zero_add]
    rfl

end RicciFlow.Pseudolocality.Compactness
