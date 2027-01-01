import Continuation.SignatureAlternatingHessian.SlotAction
import Continuation.SignatureCurvatureAlgebra.All
import Continuation.SignatureTwoFormCoordinates.All
import Continuation.SignatureOriginalCurvature.MetricCoordinates

/-! # Coordinates of the induced two-form connection curvature

The actual Levi–Civita curvature on covariant two-forms is represented by
`curvatureTwoFormMatrix`, using the same metric and orthonormal basis that
produce the curvature coefficients. No orientation of that basis is needed.
-/

noncomputable section

open scoped Manifold ContDiff BigOperators Matrix
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

namespace IndexTheory.MetricCurvature4

open CurvatureCoordinates4

private local instance : FiniteDimensional ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ Euclidean4)).finiteDimensional_of_finite

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M]
  [T2Space M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

private theorem riemannOp_basis_repr
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (i j r s : Fin 4) :
    b.repr (riemannOp (LeviCivita g) x (b i) (b j) (b s)) r =
      tensor (coefficients g x b) i j r s := by
  have hb (v : TangentSpace 𝓘(ℝ, Euclidean4) x) :
      b.repr v r = g.inner x v (b r) := by
    have h := congrArg ((g.inner x).flip (b r)) (b.sum_repr v)
    simpa only [_root_.map_sum, _root_.map_smul, ContinuousLinearMap.flip_apply,
      hON, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using h
  rw [hb, tensor_pair_swap, tensor_coefficients, frameTensor,
    metricRm04At_inner]

/-- The curvature of the actual induced two-form connection has the negative
slot-action matrix in the six increasing-pair coordinates. -/
theorem riemannOp_alternating_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (i j : Fin 4) (a : TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormCoordinates (riemannOp ((LeviCivita g).alternating 2) x (b i) (b j) a) b =
      curvatureTwoFormMatrix (coefficients g x b) i j *ᵥ twoFormCoordinates a b := by
  have hleft (s q : Fin 4) :
      a ![riemannOp (LeviCivita g) x (b i) (b j) (b s), b q] =
        ∑ r, tensor (coefficients g x b) i j r s * a ![b r, b q] := by
    let L := a.toContinuousMultilinearMap.toMultilinearMap.toLinearMap ![0, b q] 0
    have hL (v : TangentSpace 𝓘(ℝ, Euclidean4) x) : L v = a ![v, b q] := by
      change a (Function.update ![0, b q] 0 v) = _
      congr 1
      funext t
      fin_cases t <;> rfl
    have h := congrArg L (b.sum_repr (riemannOp (LeviCivita g) x (b i) (b j) (b s)))
    simp only [_root_.map_sum, _root_.map_smul, smul_eq_mul] at h
    simpa only [hL, riemannOp_basis_repr g x b hON] using h.symm
  have hright (s q : Fin 4) :
      a ![b s, riemannOp (LeviCivita g) x (b i) (b j) (b q)] =
        ∑ r, tensor (coefficients g x b) i j r q * a ![b s, b r] := by
    let L := a.toContinuousMultilinearMap.toMultilinearMap.toLinearMap ![b s, 0] 1
    have hL (v : TangentSpace 𝓘(ℝ, Euclidean4) x) : L v = a ![b s, v] := by
      change a (Function.update ![b s, 0] 1 v) = _
      congr 1
      funext t
      fin_cases t <;> rfl
    have h := congrArg L (b.sum_repr (riemannOp (LeviCivita g) x (b i) (b j) (b q)))
    simp only [_root_.map_sum, _root_.map_smul, smul_eq_mul] at h
    simpa only [hL, riemannOp_basis_repr g x b hON] using h.symm
  funext p
  change riemannOp ((LeviCivita g).alternating 2) x (b i) (b j) a
    ![b (pairLeft p), b (pairRight p)] = _
  rw [riemannOp_alternating_two_apply, hleft, hright]
  simpa only [curvatureTwoFormMatrix, twoFormValue_twoFormCoordinates] using
    (twoFormActionMatrix_mulVec (fun r s => tensor (coefficients g x b) i j r s)
      (twoFormCoordinates a b) p).symm

end IndexTheory.MetricCurvature4

end
