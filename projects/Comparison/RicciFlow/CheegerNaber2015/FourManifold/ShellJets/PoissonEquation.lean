/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.HarmonicEquation
import RicciFlow.CheegerNaber2015.RegularConvergence.TestBounds
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! The ordinary nondivergence equation for an actual original scalar in a harmonic chart. -/
noncomputable section
open Set Metric Manifold Filter
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Tensor.Coordinates
variable {n : ℕ} {r : ℝ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {φ : OpenPartialHomeomorph (Coordinates n) M}
local notation "E" => Coordinates n
local notation "U" => ball (0:E) r

/-- The coefficient contraction equals the original geometric Laplacian throughout the chart. -/
theorem IsChart.principal_eq_laplacian (h : IsChart g o r φ) {f : M → ℝ}
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (φ '' U)) {x : E} (hx : x ∈ U) :
    (∑ i, ∑ j, h.principal i j x * partialDeriv i (partialDeriv j (f ∘ φ)) x) =
      laplacian (LeviCivita g) g f (φ x) := by
  let z : coordinateBall n r := ⟨x,hx⟩
  let w (y : coordinateBall n r) := f (φ y)
  have heq : EqOn (parameterScalar w) (f ∘ φ) U := fun y hy => parameterScalar_apply w ⟨y,hy⟩
  have he := h.laplacian_eq_inverse_second_partials z (h.contMDiff_scalar_restriction hf)
  rw [h.laplacian_param hf] at he
  apply Eq.trans _ he.symm
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← partialDeriv_eqOn (partialDeriv_eqOn heq j) i hx]
  exact congrArg (· * _) (parameterScalar_apply (h.inverseEntry i j) z)

/-- The same identity in the orthonormal basis used by the interior Schauder estimate. -/
theorem IsChart.standardPrincipal_eq_laplacian (h : IsChart g o r φ) {f : M → ℝ}
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (φ '' U)) {x : E} (hx : x ∈ U) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    (∑ p, ∑ q, standardPrincipal (modelBasis n) h.principal p q x *
      jetDir (b p) (jetDir (b q) (f ∘ φ)) x) = laplacian (LeviCivita g) g f (φ x) := by
  dsimp only
  let H := fderiv ℝ (fderiv ℝ (f ∘ φ)) x
  have hd := ((h.contDiffOn_scalar_comp hf).fderiv_of_isOpen (m := 1) isOpen_ball (by simp))
    |>.differentiableOn one_ne_zero |>.differentiableAt (isOpen_ball.mem_nhds hx)
  have hj (v w : E) : jetDir v (jetDir w (f ∘ φ)) x = H v w := by
    let ev := ContinuousLinearMap.apply ℝ ℝ w
    exact DFunLike.congr_fun (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv v
  simp only [hj,contract_standardPrincipal]
  simp_rw [← hj]
  exact h.principal_eq_laplacian hf hx

end DifferentialGeometry.HarmonicRadius
