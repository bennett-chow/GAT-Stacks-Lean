/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.DriftBochner
import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity

/-! # Drift Laplacian of vector fields and their metric pairing

The weight uses the library convention `Δ_p = Δ − ∇_{grad p}`. Law's corrected
rotation equation in the outward potential convention uses `p = -f`.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-- The weighted rough Laplacian of a tangent field, using the metric connection. -/
def weightedVectorLaplacian (g : SmoothRiemannianMetric I M) (p : C^∞⟮I, M; ℝ⟯)
    (W : (x : M) → TangentSpace I x) (x : M) : TangentSpace I x :=
  connLaplacianVector g W x - (LeviCivita g) W x (gradFun g p x)

variable [NeZero (Module.finrank ℝ E)]

/-- The gradient of a function of constant drift Laplacian is drift-harmonic as a vector
field on a steady soliton. This uses the full Ricci commutation of the rough Laplacian
and gradient, together with metric compatibility and the steady soliton equation. -/
theorem weightedVectorLaplacian_gradient_eq_zero (g : SmoothRiemannianMetric I M)
    (p f : C^∞⟮I, M; ℝ⟯) (hsol : gradientRicciSoliton g p 0) {c : ℝ}
    (hf : ∀ y, weightedLaplacian g p f y = c) (x : M) :
    weightedVectorLaplacian g p (gradFun g f) x = 0 := by
  let P := gradFun g p
  let F := gradFun g f
  have hΔ : (fun y => ΔG g f y) = fun y => g.inner y (P y) (F y) + c := by
    funext y
    have h := hf y
    rw [weightedLaplacian_apply] at h
    exact sub_eq_iff_eq_add'.mp h
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => g.inner y (P y) (F y)) :=
    contMDiff_g_inner_of_smooth_sections g
    (⟨P, gradFun_contMDiff_total_section g p.contMDiff⟩ : Vec)
    (⟨F, gradFun_contMDiff_total_section g f.contMDiff⟩ : Vec)
  apply sub_eq_zero.mpr
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro v
  have hheart := heartOfBochnerInner_holds g f.contMDiff x v
  rw [inner_ricciSharp, inner_gradFun] at hheart
  change g.inner x (connLaplacianVector g F x) v =
    mvfderiv I (fun y => ΔG g f y) x v + ricciTensor g x (F x) v at hheart
  rw [hΔ,
    mvfderiv_fun_add ((hs x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mvfderiv_const] at hheart
  simp only [add_zero] at hheart
  rw [derivative_gradient_pairing g p f] at hheart
  have hR := hsol x (F x) v
  rw [zero_div, zero_mul, hessFun_symm_of_boundaryless g p.contMDiff x] at hR
  rw [← hessFun_eq_cov_grad g f.contMDiff, hessFun_symm_of_boundaryless g f.contMDiff x]
  linarith only [hheart, hR]

end BryantBlueprint
