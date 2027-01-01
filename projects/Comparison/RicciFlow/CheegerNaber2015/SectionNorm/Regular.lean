import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormDensity
import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundleInner

/-! The regular-locus bundle identity in Cheeger–Naber, Lemma 3.7 (3.8). -/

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

/-- The classical Laplacian of the norm of a smooth section on its nonzero locus.
The connection Laplacian has the trace-of-the-Hessian sign. -/
theorem laplacian_bundle_norm_of_ne_zero
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible)
    (W : Cₛ^∞⟮I; F, V⟯) {x : M} (hx : I.IsInteriorPoint x) (hW : W x ≠ 0) :
    laplacian (LeviCivita g) g (fun y => ‖W y‖) x =
      (inner ℝ (rawBundleConnLap g cov (fun y => W y) x) (W x) +
        ∑ i : Fin (Module.finrank ℝ E), ‖cov (fun y => W y) x (smoothOrthoFrame g x i x)‖ ^ 2 -
        normGradSqFun g (fun y => ‖W y‖) x) / ‖W x‖ := by
  let e : M → ℝ := fun y => inner ℝ (W y) (W y)
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e := W.contMDiff.inner_bundle W.contMDiff
  have he0 (y : M) : 0 ≤ e y := real_inner_self_nonneg
  have hepos : 0 < e x := by simpa only [e, real_inner_self_pos] using hW
  have hs (y : M) : Real.sqrt (e y) = ‖W y‖ := by
    simp only [e, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have h := laplacian_sqrt_eq_of_pos g he he0 hepos
  let A := ∑ i : Fin (Module.finrank ℝ E), ‖cov (fun y => W y) x (smoothOrthoFrame g x i x)‖ ^ 2
  let f := inner ℝ (rawBundleConnLap g cov (fun y => W y) x) (W x)
  have hb : laplacian (LeviCivita g) g e x = f + 2 * A + f := by
    change laplacian (LeviCivita g) g (fun y => inner ℝ (W y) (W y)) x = _
    rw [laplacian_inner_bundle g cov hcov W W x hx]
    simp only [real_inner_comm (W x) (rawBundleConnLap g cov (fun y => W y) x),
      real_inner_self_eq_norm_sq, A, f]
  rw [hb] at h
  simp only [hs] at h
  change laplacian (LeviCivita g) g (fun y => ‖W y‖) x =
    (f + A - normGradSqFun g (fun y => ‖W y‖) x) / ‖W x‖
  rw [h]
  field_simp [(norm_pos_iff.mpr hW).ne']
  ring

end DifferentialGeometry
