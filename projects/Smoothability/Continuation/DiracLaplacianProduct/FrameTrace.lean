import Continuation.DiracLaplacianProduct.ScalarHessian
import Continuation.DiracRawConnection.RawBundleConnectionLaplacian

/-! The original smooth frame computes the actual scalar gradient and Laplacian. -/

noncomputable section
open Bundle TauCeti.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M)

private def frameBasis (x : M) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  classical
  have hon : Orthonormal ℝ (fun i : Fin (Module.finrank ℝ E) =>
      smoothOrthoFrame g x i x) := by
    rw [orthonormal_iff_ite]
    intro i j
    let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    rfl
  exact OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge

/-- The actual gradient expands in the original orthonormal frame at its center. -/
theorem mgradient_eq_sum_smoothOrthoFrame (f : M → ℝ) (x : M) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    mgradient I f x = ∑ i : Fin (Module.finrank ℝ E),
      mvfderiv I f x (smoothOrthoFrame g x i x) • smoothOrthoFrame g x i x := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have h := ((frameBasis g x).sum_repr (mgradient I f x)).symm
  simpa only [OrthonormalBasis.repr_apply_apply, real_inner_comm,
    inner_mgradient, frameBasis, OrthonormalBasis.coe_mk] using h

/-- The original corrected frame trace is the Laplace–Beltrami operator on C² germs. -/
theorem laplaceBeltrami_eq_sum_smoothOrthoFrame [T2Space M]
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    laplaceBeltrami I f x = ∑ i : Fin (Module.finrank ℝ E),
      (mvfderiv I (fun y => mvfderiv I f y (smoothOrthoFrame g x i y)) x
        (smoothOrthoFrame g x i x) -
      mvfderiv I f x (LeviCivita g (smoothOrthoFrame g x i) x
        (smoothOrthoFrame g x i x))) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  classical
  rw [laplaceBeltrami_eq_sum_hessian I f x (frameBasis g x)]
  apply Finset.sum_congr rfl
  intro i _
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  have he := ((smoothOrthoFrame_smooth g x i) x).mdifferentiableAt (by simp)
  simp only [frameBasis, OrthonormalBasis.coe_mk]
  rw [hessian_apply_eq_mvfderiv_sub_of_contMDiffAt hf
    (smoothOrthoFrame g x i) (smoothOrthoFrame g x i) he,
    LeviCivita_eq_current_on_differentiable g (smoothOrthoFrame g x i) x he]

end DifferentialGeometry.Geometry.Connection
