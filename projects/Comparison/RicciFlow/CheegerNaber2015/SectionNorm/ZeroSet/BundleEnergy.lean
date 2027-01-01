import RicciFlow.CheegerNaber2015.SectionNorm.Distribution

/-! Smoothness of the full covariant derivative energy of a bundle section
and its control of all regularized norm gradients. -/

noncomputable section
open Bundle Manifold CovariantDerivative
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

/-- The squared Hilbert–Schmidt norm of ∇W in a Riemannian orthonormal basis. -/
def bundleDerivativeEnergy (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (W : Cₛ^∞⟮I; F, V⟯) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ‖cov (fun y => W y) x (smoothOrthoFrame g x i x)‖ ^ 2

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ F] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V] in
theorem bundleDerivativeEnergy_nonneg (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) (W : Cₛ^∞⟮I; F, V⟯) (x : M) :
    0 ≤ bundleDerivativeEnergy g cov W x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- The product rule for the actual bundle Laplacian exhibits the energy as
a difference of smooth scalar contractions. -/
theorem bundleDerivativeEnergy_eq_laplacian (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (W : Cₛ^∞⟮I; F, V⟯) (x : M) :
    bundleDerivativeEnergy g cov W x =
      laplacian (LeviCivita g) g (fun y => inner ℝ (W y) (W y)) x / 2 -
        inner ℝ (rawBundleConnLap g cov (fun y => W y) x) (W x) := by
  have h := laplacian_inner_bundle g cov hcov W W x BoundarylessManifold.isInteriorPoint
  rw [real_inner_comm (W x) (rawBundleConnLap g cov (fun y => W y) x)] at h
  simp only [real_inner_self_eq_norm_sq] at h
  simp only [real_inner_self_eq_norm_sq, bundleDerivativeEnergy]
  rw [real_inner_comm (W x) (rawBundleConnLap g cov (fun y => W y) x)]
  linarith

theorem bundleDerivativeEnergy_contMDiff (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (W : Cₛ^∞⟮I; F, V⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (bundleDerivativeEnergy g cov W) := by
  let e : C^∞⟮I, M; ℝ⟯ := ⟨_, W.contMDiff.inner_bundle W.contMDiff⟩
  have hL := rawBundleConnLap_contMDiff g cov W
  apply ((Δ_g_contMDiff g e).div_const 2 |>.sub (hL.inner_bundle W.contMDiff)).congr
  intro x
  exact (bundleDerivativeEnergy_eq_laplacian g cov hcov W x).trans
    (by
      change laplacian (LeviCivita g) g e x / 2 - _ = ΔG g e x / 2 - _
      rw [laplacian_levi_eq g e.contMDiff]
      rfl)

omit [I.Boundaryless] [T2Space M] in
/-- Ordinary Kato with a uniform constant for every positive square-root
regularization of the section norm, including points where W vanishes. -/
theorem regularized_bundle_norm_grad_sq_le (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) (hcov : cov.IsMetricCompatible) (W : Cₛ^∞⟮I; F, V⟯)
    {ε : ℝ} (hε : 0 < ε) (x : M) :
    normGradSqFun g (fun y => Real.sqrt (ε + ‖W y‖ ^ 2)) x ≤ bundleDerivativeEnergy g cov W x := by
  let A := bundleDerivativeEnergy g cov W x
  let e := fun y => ‖W y‖ ^ 2
  let q := fun y => Real.sqrt (ε + e y)
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e := by
    simpa only [e, real_inner_self_eq_norm_sq] using W.contMDiff.inner_bundle W.contMDiff
  have he0 (y : M) : 0 ≤ e y := sq_nonneg _
  have hq := contMDiff_sqrt_pos_add e he he0 hε
  have hqpos : 0 < q x := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (he0 x))
  have hsq (y : M) : q y * q y = ε + e y := Real.mul_self_sqrt (add_nonneg hε.le (he0 y))
  have hgrad := gradientFun_mul_self g (hq.mdifferentiableAt (by simp) (x := x))
  change gradientFun g (fun y => q y * q y) x = _ at hgrad
  rw [funext hsq, gradientFun_add g mdifferentiableAt_const (he.mdifferentiableAt (by simp)),
    gradientFun_const, zero_add] at hgrad
  have hge : normGradSqFun g e x = (2 * q x) ^ 2 * normGradSqFun g q x := by
    change g.inner x (gradientFun g e x) (gradientFun g e x) = _
    rw [hgrad]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change (2 * q x) * ((2 * q x) * normGradSqFun g q x) = _
    ring
  have hB (i j : Fin (Module.finrank ℝ E)) : g.inner x (smoothOrthoFrameBasis g x i)
      (smoothOrthoFrameBasis g x j) = if i = j then 1 else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    simpa only [smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g x i j
  have hg := normGradSqFun_inner_self_le_sum_covariantDerivative g cov hcov
    (fun y => W y) W.mdifferentiableAt (smoothOrthoFrameBasis g x) hB
  have hb : normGradSqFun g e x ≤ 4 * e x * A := by
    simpa only [e, A, bundleDerivativeEnergy, smoothOrthoFrameBasis_apply,
      real_inner_self_eq_norm_sq] using hg
  rw [hge] at hb
  change normGradSqFun g q x ≤ A
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hqpos)).mp
  nlinarith only [hb, congrArg (· * A) (hsq x),
    mul_nonneg hε.le (bundleDerivativeEnergy_nonneg g cov W x)]

end DifferentialGeometry
