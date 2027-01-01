/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ComponentSplittingScaling
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ComponentSplittingFailureRadii

/-! Reversible centering and actual metric scaling for failed normalizations. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Simultaneous scaling preserves actual component splitting in both directions. -/
theorem IsComponentSplittingOnBall.scaleMetric_iff
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o : M} {r ε c : ℝ} (hc : 0 < c) :
    IsComponentSplittingOnBall (DifferentialGeometry.scaleMetric c hc g)
      (fun a => Real.sqrt c • u a) o (Real.sqrt c * r) ε ↔
      IsComponentSplittingOnBall g u o r ε := by
  refine ⟨fun h => ?_, fun h => h.scaleMetric hc⟩
  have hg : DifferentialGeometry.scaleMetric c⁻¹ (inv_pos.mpr hc)
      (DifferentialGeometry.scaleMetric c hc g) = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [scaleMetric_inner, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have h := h.scaleMetric (inv_pos.mpr hc)
  simpa only [hg, Real.sqrt_inv, smul_smul, inv_mul_cancel₀ hs, one_smul,
    ← mul_assoc, one_mul] using h

variable [I.Boundaryless]

/-- Subtracting coordinate constants preserves component splitting in both directions. -/
theorem IsComponentSplittingOnBall.sub_const_iff
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o : M} {r ε : ℝ} (b : Fin k → ℝ) :
    IsComponentSplittingOnBall g (fun a x => u a x - b a) o r ε ↔
      IsComponentSplittingOnBall g u o r ε := by
  refine ⟨fun h => ?_, fun h => h.sub_const b⟩
  simpa only [Pi.neg_apply, sub_neg_eq_add, sub_add_cancel] using h.sub_const (-b)

/-- A fixed matrix acts compatibly with centering and simultaneous geometric scaling. -/
theorem componentSplitting_matrix_centered_scaling_iff
    {g : SmoothRiemannianMetric I M} {k l : ℕ} {u : Fin k → M → ℝ}
    (A : Matrix (Fin l) (Fin k) ℝ) (b : Fin k → ℝ)
    {o : M} {r ε c : ℝ} (hc : 0 < c) :
    IsComponentSplittingOnBall (scaleMetric c hc g)
      (fun a y => ∑ j, A a j * (Real.sqrt c * (u j y - b j)))
      o (Real.sqrt c * r) ε ↔
    IsComponentSplittingOnBall g (fun a y => ∑ j, A a j * u j y) o r ε := by
  have hfun : (fun a y => ∑ j, A a j * (Real.sqrt c * (u j y - b j))) =
      (fun a => Real.sqrt c • (fun y => (∑ j, A a j * u j y) - ∑ j, A a j * b j)) := by
    funext a y
    simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
  rw [hfun, IsComponentSplittingOnBall.scaleMetric_iff hc]
  exact IsComponentSplittingOnBall.sub_const_iff (fun a => ∑ j, A a j * b j)

/-- An actual failing radius becomes a failing unit radius after centering and
blow-up, while every admissible radius from two onward has a good normalization. -/
theorem componentSplitting_failed_radius_rescale
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {x : M} {s ε r : ℝ} (hr : 0 < r)
    (hf : r ∈ componentSplittingFailureRadii g u x s ε)
    (hgood : ∀ t, 2 * r ≤ t → t ≤ 1 / 2 → s ≤ t →
      ∃ A : Matrix (Fin k) (Fin k) ℝ, A.IsLowerTriangular ∧
        (∀ a, 0 < A a a) ∧ IsComponentSplittingOnBall g
          (fun a y => ∑ b, A a b * u b y) x t ε) :
    let g' := scaleMetric (r⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hr)) g
    let w := fun a y => r⁻¹ * (u a y - u a x)
    (¬∃ A : Matrix (Fin k) (Fin k) ℝ, A.IsLowerTriangular ∧
      (∀ a, 0 < A a a) ∧ IsComponentSplittingOnBall g'
        (fun a y => ∑ b, A a b * w b y) x 1 ε) ∧
    ∀ R, 2 ≤ R → R ≤ 1 / (2 * r) →
      ∃ A : Matrix (Fin k) (Fin k) ℝ, A.IsLowerTriangular ∧
        (∀ a, 0 < A a a) ∧ IsComponentSplittingOnBall g'
          (fun a y => ∑ b, A a b * w b y) x R ε := by
  dsimp only
  have htransfer (A : Matrix (Fin k) (Fin k) ℝ) (R : ℝ) :
      IsComponentSplittingOnBall
        (scaleMetric (r⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hr)) g)
        (fun a y => ∑ b, A a b * (r⁻¹ * (u b y - u b x))) x R ε ↔
      IsComponentSplittingOnBall g (fun a y => ∑ b, A a b * u b y) x (r * R) ε := by
    have heq : r⁻¹ * (r * R) = R := by field_simp [hr.ne']
    simpa only [Real.sqrt_sq (inv_nonneg.mpr hr.le), heq] using
      (componentSplitting_matrix_centered_scaling_iff (g := g) (u := u)
        (o := x) (r := r * R) (ε := ε) A (fun a => u a x)
        (sq_pos_of_pos (inv_pos.mpr hr)))
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hAt, hAp, hA⟩
    apply hf.2.2.2
    exact ⟨A, hAt, hAp, by simpa only [mul_one] using (htransfer A 1).mp hA⟩
  · intro R hR hcap
    have hlarge : 2 * r ≤ r * R := by nlinarith
    have hhalf : r * R ≤ 1 / 2 := by
      have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hr)).mp hcap
      nlinarith
    have hthreshold : s ≤ r * R := hf.2.2.1.trans (by nlinarith)
    obtain ⟨A, hAt, hAp, hA⟩ := hgood (r * R) hlarge hhalf hthreshold
    exact ⟨A, hAt, hAp, (htransfer A R).mpr hA⟩
end DifferentialGeometry
