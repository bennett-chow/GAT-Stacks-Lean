/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.VectorPairing
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.StabilityTrace
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.StrainTrace
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.Tangency
import DifferentialGeometry.Geometry.Connection.ChartFrame.OrthonormalBasis

/-! # Harmonicity of the drift divergence of corrected rotations

The two Ricci–strain pairings cancel for the trace of the steady stability equation
and the field's action on the potential. The source field solves the vector drift
equation of Law. The sign convention is `Ric = Hess f`, `p = -f`.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
local notation "TwoField" =>
  Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) 2

/-- The gradient as a smooth tangent field, using the same metric as the product rule. -/
def smoothGradientField (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) : Vec :=
  ⟨gradFun g f, gradFun_contMDiff_total_section g f.contMDiff⟩

/-- In the outward convention the Hessian of the potential is the Ricci tensor. -/
theorem hessian_outward_potential (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hsol : gradientRicciSoliton g (-f) 0) (x : M) (v w : TangentSpace I x) :
    hessFun g f x v w = ricciTensor g x v w := by
  have h := hsol x v w
  have hn : ⇑(-f) = (-1 : ℝ) • (f : M → ℝ) := by
    ext y
    simp
  rw [hn, hessFun_smul, zero_div, zero_mul] at h
  change ricciTensor g x v w + (-1) * hessFun g f x v w = 0 at h
  linarith

variable [NeZero (Module.finrank ℝ E)]

/-- Twice the contraction of the derivatives of the vector field and potential gradient
equals the pairing of Ricci with the field's strain. -/
theorem derivativePairing_potential_eq_ricci_strain (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hsol : gradientRicciSoliton g (-f) 0) (W : Vec) (x : M)
    (h : Tensor0SSpace 2 I x)
    (hh : ∀ u v, h (vec2 (I := I) u v) = lieDerivMetric g W x u v) :
    2 * vectorDerivativePairing g W (smoothGradientField g f) x =
      inner0S g x 2 (metricRicciAt g x) h := by
  classical
  let e := smoothOrthoFrameBasis g x
  have he i j : g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    simpa only [e, smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g x i j
  let A i j := g.inner x ((LeviCivita g) W x (e i)) (e j)
  let R i j := ricciTensor g x (e i) (e j)
  have hR i j : g.inner x (e j) ((LeviCivita g) (smoothGradientField g f) x (e i)) =
      R i j := by
    rw [g.symm]
    exact (hessFun_eq_cov_grad g f.contMDiff x (e i) (e j)).symm.trans
      (hessian_outward_potential g f hsol x (e i) (e j))
  have hprod : vectorDerivativePairing g W (smoothGradientField g f) x =
      ∑ i, ∑ j, A i j * R i j := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← smoothOrthoFrameBasis_apply g x i]
    change g.inner x ((LeviCivita g) W x (e i)) ((LeviCivita g) (smoothGradientField g f) x
      (e i)) = _
    rw [g_inner_eq_orthonormal_parseval_sum g x _ _ e he]
    simp only [hR, A]
  have hstrain i j : h (vec2 (I := I) (e i) (e j)) = A i j + A j i := by
    rw [hh, cartan_formula_for_lie_deriv_metric, g.symm x (e i)]
  have hsym : (∑ i, ∑ j, R i j * A j i) = ∑ i, ∑ j, A i j * R i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm, show R i j = R j i from ricciTensor_symm g x (e i) (e j)]
  rw [hprod, inner0S_two_eq_coord g x e _ (metricInverseInBasis_of_orthonormal g e he)]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change 2 * _ = ∑ i, ∑ j, metricRicciAt g x (vec2 (I := I) (e i) (e j)) *
    h (vec2 (I := I) (e i) (e j))
  simp only [metricRicciAt_apply_eq_ricciTensor, hstrain]
  change 2 * _ = ∑ i, ∑ j, R i j * (A i j + A j i)
  simp only [mul_add, Finset.sum_add_distrib, hsym]
  rw [two_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- Law's elliptic vector and tensor equations imply harmonicity of the actual scalar
`div_g W + df(W)` on a normalized steady soliton. -/
theorem driftDivergence_harmonic (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hsol : gradientRicciSoliton g (-f) 0) {c : ℝ}
    (hf : ∀ y, weightedLaplacian g (-f) f y = c) (W : Vec)
    (hW : ∀ x, weightedVectorLaplacian g (-f) W x = 0)
    (h : TwoField) (hh : ∀ x u v, h x (vec2 (I := I) u v) = lieDerivMetric g W x u v)
    (hstab : SteadyStabilityEquation g (-f) h) (x : M) :
    weightedLaplacian g (-f) (outwardDriftDivergence g f W) x = 0 := by
  let X := smoothGradientField g f
  have hX : weightedVectorLaplacian g (-f) X x = 0 :=
    weightedVectorLaplacian_gradient_eq_zero g (-f) f hsol hf x
  have hD : outwardDriftDivergence g f W =
      (1 / 2 : ℝ) • tensorTrace g h + vectorPairing g W X := by
    ext y
    change divergenceG g W y + mvfderiv I f y (W y) =
      (1 / 2 : ℝ) * metricTracePair0SAt g (h y) + g.inner y (W y) (gradFun g f y)
    have hg : g.inner y (W y) (gradFun g f y) = mvfderiv I f y (W y) :=
      inner_gradFun_right g f y (W y)
    rw [trace_strain_eq_two_divergence g W y (h y) (hh y), hg]
    ring
  rw [hD, weightedLaplacian_add, weightedLaplacian_const_smul,
    weightedLaplacian_trace_of_steady_stability g (-f) h hstab,
    weightedLaplacian_vectorPairing, hX, hW,
    derivativePairing_potential_eq_ricci_strain g f hsol W x (h x) (hh x)]
  simp

end BryantBlueprint
