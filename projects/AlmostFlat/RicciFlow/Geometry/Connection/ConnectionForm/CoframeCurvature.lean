/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ConnectionForm.Coframe
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Sections

/-! # Actual curvature in an orthonormal coframe

The curvature of the usual coefficient field is exactly the given bundle
connection's curvature, conjugated by the same coframe. This connects matrix
curvature estimates to the geometric operator without assuming the identity.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : E → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V]

/-- The coefficient curvature is the actual curvature operator in this coframe,
with the same `D_X D_Y - D_Y D_X - D_[X,Y]` sign convention. -/
theorem coframeCoefficients_curvature
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) [hcov : ContMDiffCovariantDerivative cov ∞]
    (q : ∀ x, V x ≃ₗᵢ[ℝ] F)
    (hq : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V)))
    (x X Y : E) (u : F) :
    connectionFormCurvature (cov.coframeCoefficients q) x X Y u =
      q x (riemannOp cov x ((NormedSpace.fromTangentSpace x).symm X)
        ((NormedSpace.fromTangentSpace x).symm Y) ((q x).symm u)) := by
  let Z : ∀ y, V y := fun y => (q y).symm u
  let W (v : E) (y : E) : TangentSpace 𝓘(ℝ, E) y :=
    (NormedSpace.fromTangentSpace y).symm v
  have hW (v : E) : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (W v)) := by
    apply (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ)).mpr
    exact contDiff_const
  have hZ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% Z) := hq u
  have hq1 (y : E) (w : F) := (hq w y).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have he (v : E) : connectionFormCovDeriv (cov.coframeCoefficients q) (fun _ => u) v =
      fun y => q y (covApply cov (W v) Z y) := by
    funext y
    simpa only [Z, W, covApply, LinearIsometryEquiv.apply_symm_apply] using
      cov.coframeCoefficients_covariantDerivative q (hq1 y)
        ((hZ y).mdifferentiableAt (by simp)) v
  have hc := connectionFormCovDeriv_commutator
    ((cov.contDiff_coframeCoefficients hcov q hq).differentiable (by simp) x)
    (contDiffAt_const (c := u) (n := 2)) X Y
  rw [he Y, he X,
    cov.coframeCoefficients_covariantDerivative q (hq1 x)
      (covApply_mdifferentiableAt (hW Y) (by simpa using hZ)),
    cov.coframeCoefficients_covariantDerivative q (hq1 x)
      (covApply_mdifferentiableAt (hW X) (by simpa using hZ))] at hc
  have hbr : VectorField.mlieBracket 𝓘(ℝ, E) (W X) (W Y) x = 0 := by
    rw [← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change VectorField.lieBracketWithin ℝ (fun _ : E => X) (fun _ : E => Y) univ x = 0
    simp [VectorField.lieBracketWithin]
  rw [riemannOp_apply_smooth cov (hW X) (hW Y) hZ, riemannSec_def,
    hbr, map_zero, sub_zero, map_sub]
  exact hc.symm

end CovariantDerivative
