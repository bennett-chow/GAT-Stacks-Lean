/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Connection.NormGradient
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.RegularizedSqrt
import DifferentialGeometry.Geometry.Connection.ChartFrame.OrthonormalBasis

/-! Positive regularizations of the norm of a smooth metric-bundle section. -/
noncomputable section
open Bundle Manifold CovariantDerivative
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

/-- The actual bundle Bochner formula and ordinary Kato inequality give a uniform
lower bound for every positive norm regularization, including at zeros of the section. -/
theorem laplacian_regularized_bundle_norm_ge
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (W : Cₛ^∞⟮I; F, V⟯) {x : M} (hx : I.IsInteriorPoint x)
    {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 < ε)
    (hforce : -b ≤ inner ℝ (rawBundleConnLap g cov (fun y => W y) x)
      (‖W x‖⁻¹ • W x)) :
    -b ≤ laplacian (LeviCivita g) g (fun y => Real.sqrt (ε + ‖W y‖ ^ 2)) x := by
  let e : M → ℝ := fun y => inner ℝ (W y) (W y)
  let A : ℝ := ∑ i : Fin (Module.finrank ℝ E),
    ‖cov (fun y => W y) x (smoothOrthoFrame g x i x)‖ ^ 2
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e := W.contMDiff.inner_bundle W.contMDiff
  have he0 (y : M) : 0 ≤ e y := real_inner_self_nonneg
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hforce' : -b * ‖W x‖ ≤
      inner ℝ (rawBundleConnLap g cov (fun y => W y) x) (W x) := by
    by_cases hz : W x = 0
    · simp [hz]
    · have hp : 0 < ‖W x‖ := norm_pos_iff.mpr hz
      have hm := mul_le_mul_of_nonneg_right hforce hp.le
      rw [inner_smul_right, mul_right_comm,
        inv_mul_cancel₀ hp.ne', one_mul] at hm
      exact hm
  have hΔ := laplacian_inner_bundle g cov hcov W W x hx
  have hΔ' : 2 * A - 2 * b * Real.sqrt (e x) ≤
      laplacian (LeviCivita g) g e x := by
    have hsqrt : Real.sqrt (e x) = ‖W x‖ := by
      simp only [e, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [real_inner_comm (W x)] at hΔ
    rw [real_inner_comm] at hforce'
    have hAe : (∑ i : Fin (Module.finrank ℝ E),
        inner ℝ (cov (fun y => W y) x (smoothOrthoFrame g x i x))
          (cov (fun y => W y) x (smoothOrthoFrame g x i x))) = A := by
      simp only [A, real_inner_self_eq_norm_sq]
    rw [hAe] at hΔ
    change laplacian (LeviCivita g) g e x =
      inner ℝ (W x) (rawBundleConnLap g cov (fun y => W y) x) + 2 * A +
      inner ℝ (W x) (rawBundleConnLap g cov (fun y => W y) x) at hΔ
    rw [hsqrt]
    linarith
  have hB (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (smoothOrthoFrameBasis g x i) (smoothOrthoFrameBasis g x j) =
        if i = j then 1 else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    simpa only [smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g x i j
  have hg := normGradSqFun_inner_self_le_sum_covariantDerivative
    g cov hcov (fun y => W y) W.mdifferentiableAt (smoothOrthoFrameBasis g x) hB
  have hg' : normGradSqFun g e x ≤ 4 * A * e x := by
    simpa only [e, A, smoothOrthoFrameBasis_apply, real_inner_self_eq_norm_sq,
      mul_assoc, mul_comm, mul_left_comm] using hg
  simpa only [e, real_inner_self_eq_norm_sq] using
    laplacian_sqrt_pos_add_ge_of_sqrt_energy_bound g he he0 hA hb hε hΔ' hg'
end DifferentialGeometry
