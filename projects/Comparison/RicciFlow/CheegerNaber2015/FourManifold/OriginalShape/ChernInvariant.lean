/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.TangentialRicci

/-! A basis-independent formula for the four-dimensional scalar Chern boundary density. -/
noncomputable section
open Manifold
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Connection Geometry.Curvature Geometry.Riemannian
  Tensor0SBundle Metric.SplitCone

section Algebra
variable {T : Type*} [AddCommGroup T] [Module ℝ T]

/-- Evaluate the boundary polynomial using the determinant of the shape and the trace
of its contraction against the tangential part of the ambient curvature. -/
def chernTraceDensity (S R : Module.End ℝ T) : ℝ :=
  (2 * LinearMap.det S + LinearMap.trace ℝ T S * LinearMap.trace ℝ T R / 2 -
    LinearMap.trace ℝ T (R.comp S)) / (4 * Real.pi^2)

theorem chernTraceDensity_eq_principal (S R : Module.End ℝ T) (b : Module.Basis (Fin 3) ℝ T)
    (κ K : Fin 3 → ℝ) (hS : ∀ i, S (b i) = κ i • b i)
    (hR : ∀ i, b.repr (R (b i)) i = K (i + 1) + K (i + 2)) :
    chernTraceDensity S R = chernBoundaryPolynomial κ K := by
  classical
  have hm : LinearMap.toMatrix b b S = Matrix.diagonal κ := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [LinearMap.toMatrix_apply,hS]
    · simp [LinearMap.toMatrix_apply,hS,hij]
  have hs : LinearMap.det S = κ 0 * κ 1 * κ 2 := by
    rw [← LinearMap.det_toMatrix b,hm,Matrix.det_diagonal,Fin.prod_univ_three]
  have ht (A : Module.End ℝ T) : LinearMap.trace ℝ T A = ∑ i, b.repr (A (b i)) i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace,Matrix.diag,LinearMap.toMatrix_apply]
  have he i : b.repr (S (b i)) i = κ i := by simp [hS]
  have hc i : b.repr ((R.comp S) (b i)) i = κ i * (K (i + 1) + K (i + 2)) := by
    simp [hS,hR]
  rw [chernTraceDensity,hs,ht,ht,ht]
  simp only [he,hR,hc,chernBoundaryPolynomial,Fin.sum_univ_three]
  norm_num
  ring

end Algebra

local notation "V₄" => EuclideanSpace ℝ (Fin 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] {Q : RoundSphereQuotient V₄ 3}

/-- Curvature of a tangent plane, without any normalization. Its symmetry also holds
on degenerate planes. -/
private theorem plane_symm (g : SmoothRiemannianMetric (𝓡 4) M) (x : M)
    (v w : TangentSpace (𝓡 4) x) :
    metricRm04StandardAt g x v w w v = metricRm04StandardAt g x w v v w := by
  simp only [DifferentialGeometry.CheegerGromovCompactness.metricRm04StandardAt_eq_inner_riemannOp]
  rw [g.symm x v,g.symm x w]
  exact riemannOp_inner_pair_symm g x v w w v

private theorem plane_self (g : SmoothRiemannianMetric (𝓡 4) M) (x : M)
    (v : TangentSpace (𝓡 4) x) : metricRm04StandardAt g x v v v v = 0 := by
  rw [DifferentialGeometry.CheegerGromovCompactness.metricRm04StandardAt_eq_inner_riemannOp]
  have h := congrArg (fun w => g.inner x v w) (riemannOp_swap (LeviCivita g) x v v v)
  simp only [map_neg] at h
  linarith

/-- The canonical scalar of the original boundary uses the induced angular metric, the
original defining function, and ambient curvature. -/
def originalChernBoundaryDensity (h : SmoothRiemannianMetric (𝓡 3) Q.Q)
    (g : SmoothRiemannianMetric (𝓡 4) M) (u : M → ℝ) (j : Q.Q → M) (z : Q.Q) : ℝ :=
  chernTraceDensity (angularShapeOperator h z (sliceSecondForm g u j z))
    (angularShapeOperator h z (angularRicciForm h g j z))

/-- In every orthonormal principal frame the canonical scalar is the Chern polynomial
with the genuine ambient sectional curvatures of the three complementary planes. -/
theorem originalChernBoundaryDensity_eq_principal (h : SmoothRiemannianMetric (𝓡 3) Q.Q)
    (g : SmoothRiemannianMetric (𝓡 4) M) (u : M → ℝ) (j : Q.Q → M) (z : Q.Q)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) z))
    (hb : ∀ i k, h.inner z (b i) (b k) = if i = k then 1 else 0)
    (κ : Fin 3 → ℝ) (hκ : ∀ i, angularShapeOperator h z (sliceSecondForm g u j z) (b i) =
      κ i • b i) (hj : ∀ v w, h.inner z v w =
        g.inner (j z) (mfderiv (𝓡 3) (𝓡 4) j z v) (mfderiv (𝓡 3) (𝓡 4) j z w)) :
    let E (i : Fin 3) := mfderiv (𝓡 3) (𝓡 4) j z (b i)
    originalChernBoundaryDensity h g u j z =
      chernBoundaryPolynomial κ (fun i => sectionalCurvature g (j z) (E (i+1)) (E (i+2))) := by
  let E (i : Fin 3) := mfderiv (𝓡 3) (𝓡 4) j z (b i)
  let P (a c : Fin 3) := metricRm04StandardAt g (j z) (E a) (E c) (E c) (E a)
  have hon (i k : Fin 3) : g.inner (j z) (E i) (E k) = if i = k then 1 else 0 :=
    (hj _ _).symm.trans (hb i k)
  have hsec (i k : Fin 3) (hik : i ≠ k) : sectionalCurvature g (j z) (E i) (E k) = P i k :=
    sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal _ _ _ _
      (by simp [hon]) (by simp [hon]) (by simp [hon,hik])
  have hself (i : Fin 3) : P i i = 0 := plane_self ..
  have hswap (i k : Fin 3) : P i k = P k i := plane_symm ..
  apply chernTraceDensity_eq_principal _ _ b _ _ hκ
  intro i
  rw [angular_repr_of_orthonormal h z b hb,inner_angularShapeOperator,
    angularRicciForm_eq_sum h g j z b hb]
  change (∑ k, P k i) = sectionalCurvature g (j z) (E ((i+1)+1)) (E ((i+1)+2)) +
    sectionalCurvature g (j z) (E ((i+2)+1)) (E ((i+2)+2))
  have hcyc (k : Fin 3) := hsec (k+1) (k+2) (by fin_cases k <;> decide)
  rw [hcyc (i+1),hcyc (i+2)]
  fin_cases i <;> simp only [Fin.sum_univ_three] <;> norm_num <;> grind

end DifferentialGeometry.FourManifold
