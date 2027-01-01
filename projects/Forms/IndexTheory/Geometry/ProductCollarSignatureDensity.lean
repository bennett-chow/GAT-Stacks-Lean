import IndexTheory.Geometry.SignatureCurvatureDensity4
import IndexTheory.Geometry.PontryaginForm4
import IndexTheory.Geometry.MetricFrameUnit
import IndexTheory.Geometry.MetricCurvatureCoordinates4
import IndexTheory.Algebra.HodgeCurvatureBlocks4
import DifferentialGeometry.Geometry.Curvature.MetricPairing
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Defs

/-!
# The signature density vanishes on product collars

If the curvature annihilates a unit tangent vector at a point, in the first or third slot,
then the signature density and the first Pontryagin form vanish there. In particular they
vanish identically for a metric carrying a parallel unit vector field, such as `∂ₜ` for a
product metric `dt² + h`. The algebraic core: `tr(⋆R²) = 0` when every curvature coordinate
with an index `0` vanishes.
-/
/-! # Vanishing of the signature density when the curvature annihilates a unit vector -/
noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators Matrix

namespace IndexTheory

namespace CurvatureCoordinates4

/-- **Algebra.** If every curvature component with first index `0` vanishes (equivalently, by the
curvature symmetries, every component carrying an index `0`), then `tr(⋆ R²) = 0`. -/
theorem trace_hodgeStar_sq_eq_zero_of_tensor_zero (c : Coefficients)
    (h : ∀ j k l, tensor c 0 j k l = 0) :
    Matrix.trace (hodgeStarMatrix * (matrix c * matrix c)) = 0 := by
  have h00 : c.a00 = 0 := by simpa [tensor, twoFormValue, matrix] using h 1 0 1
  have h01 : c.a01 = 0 := by simpa [tensor, twoFormValue, matrix] using h 1 0 2
  have h02 : c.a02 = 0 := by simpa [tensor, twoFormValue, matrix] using h 1 0 3
  have h03 : c.a03 = 0 := by simpa [tensor, twoFormValue, matrix] using h 1 1 2
  have h04 : c.a04 = 0 := by simpa [tensor, twoFormValue, matrix] using h 1 1 3
  have h05 : c.a05 = 0 := by simpa [tensor, twoFormValue, matrix] using h 1 2 3
  have h11 : c.a11 = 0 := by simpa [tensor, twoFormValue, matrix] using h 2 0 2
  have h12 : c.a12 = 0 := by simpa [tensor, twoFormValue, matrix] using h 2 0 3
  have h13 : c.a13 = 0 := by simpa [tensor, twoFormValue, matrix] using h 2 1 2
  have h14 : c.a14 = 0 := by simpa [tensor, twoFormValue, matrix] using h 2 1 3
  have h15 : c.a15 = 0 := by simpa [tensor, twoFormValue, matrix] using h 2 2 3
  have h22 : c.a22 = 0 := by simpa [tensor, twoFormValue, matrix] using h 3 0 3
  have h24 : c.a24 = 0 := by simpa [tensor, twoFormValue, matrix] using h 3 1 3
  have h25 : c.a25 = 0 := by simpa [tensor, twoFormValue, matrix] using h 3 2 3
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp [hodgeStarMatrix, matrix, Fin.sum_univ_succ, h00, h01, h02, h03, h04, h05, h11, h12, h13,
    h14, h15, h22, h24, h25]

end CurvatureCoordinates4

open CurvatureCoordinates4 MetricCurvature4

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

open scoped Matrix.Norms.Frobenius in
/-- The signature density vanishes in any positive orthonormal frame whose first vector is
annihilated by the curvature tensor. -/
theorem metricSignatureDensity4_eq_zero_of_frameTensor_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hpos : e.orientation = o.orientation x)
    (h0 : ∀ j k l, frameTensor g x e 0 j k l = 0) :
    metricSignatureDensity4 g o x = 0 := by
  have ht : ∀ j k l, tensor (coefficients g x e) 0 j k l = 0 := by
    intro j k l
    rw [tensor_coefficients]
    exact h0 j k l
  rw [metricSignatureDensity4_eq_weyl_norm g o x e hON hpos,
    ← trace_hodgeStar_matrix_sq_eq_weyl_norm, trace_hodgeStar_sq_eq_zero_of_tensor_zero _ ht,
    mul_zero]

/-- **Geometry.** If a unit vector `X` satisfies `Rm(X, ·, ·, ·) = 0` at `x`, the signature
density vanishes at `x`. -/
theorem metricSignatureDensity4_eq_zero_of_rm04_unit
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (X : TangentSpace 𝓘(ℝ, Euclidean4) x) (hX : g.inner x X X = 1)
    (h : ∀ a b c, metricRm04At g x (vec4 X a b c) = 0) :
    metricSignatureDensity4 g o x = 0 := by
  obtain ⟨e, hON, hpos, he0⟩ := exists_pos_metricOrthonormalBasis_first_eq (n := 2) g o x X hX
  refine metricSignatureDensity4_eq_zero_of_frameTensor_zero g o x e hON hpos fun j k l => ?_
  rw [frameTensor_eq_neg, he0, h, neg_zero]

/-- The same conclusion from `Rm(·, ·, X, ·) = 0` (equivalently `R(·,·)X = 0`). -/
theorem metricSignatureDensity4_eq_zero_of_rm04_third_unit
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (X : TangentSpace 𝓘(ℝ, Euclidean4) x) (hX : g.inner x X X = 1)
    (h : ∀ a b c, metricRm04At g x (vec4 a b X c) = 0) :
    metricSignatureDensity4 g o x = 0 := by
  obtain ⟨e, hON, hpos, he0⟩ := exists_pos_metricOrthonormalBasis_first_eq (n := 2) g o x X hX
  refine metricSignatureDensity4_eq_zero_of_frameTensor_zero g o x e hON hpos fun j k l => ?_
  rw [frameTensor_skew_first]
  change -metricRm04At g x (vec4 (e k) (e l) (e 0) (e j)) = 0
  rw [he0, h, neg_zero]

/-- Under the hypothesis of `metricSignatureDensity4_eq_zero_of_rm04_unit`, the Chern–Weil
Pontryagin form vanishes at `x`. -/
theorem pontryaginFormAt_eq_zero_of_rm04_unit
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (X : TangentSpace 𝓘(ℝ, Euclidean4) x) (hX : g.inner x X X = 1)
    (h : ∀ a b c, metricRm04At g x (vec4 X a b c) = 0) :
    pontryaginFormAt g x = 0 := by
  rw [pontryaginFormAt_eq_smul_metricVolumeFormAt g o x,
    metricSignatureDensity4_eq_zero_of_rm04_unit g o x X hX h, mul_zero, zero_smul]

/-- A parallel vector field is annihilated by the curvature: `R(v, w) T = 0`. -/
theorem riemannOp_apply_parallel_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (T : Cₛ^∞⟮𝓘(ℝ, Euclidean4); Euclidean4, (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _)⟯)
    (hpar : ∀ (z : M) (u : TangentSpace 𝓘(ℝ, Euclidean4) z),
      (LeviCivita g).toFun (fun y => T y) z u = 0)
    (x : M) (v w : TangentSpace 𝓘(ℝ, Euclidean4) x) :
    riemannOp (LeviCivita g) x v w (T x) = 0 := by
  obtain ⟨X, hXx⟩ := ContMDiffSection.exists_eq_at (I := 𝓘(ℝ, Euclidean4)) (n := (⊤ : ℕ∞))
    (F := Euclidean4) (V := (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _)) x v
  obtain ⟨Y, hYx⟩ := ContMDiffSection.exists_eq_at (I := 𝓘(ℝ, Euclidean4)) (n := (⊤ : ℕ∞))
    (F := Euclidean4) (V := (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _)) x w
  have hYZ : covApply (LeviCivita g) (fun y => Y y) (fun y => T y) = (0 : ℝ) • (fun y => Y y) := by
    funext z
    rw [Pi.smul_apply, zero_smul]
    exact hpar z (Y z)
  have hXZ : covApply (LeviCivita g) (fun y => X y) (fun y => T y) = (0 : ℝ) • (fun y => X y) := by
    funext z
    rw [Pi.smul_apply, zero_smul]
    exact hpar z (X z)
  have hcY : (LeviCivita g).toFun ((0 : ℝ) • fun y => Y y) x =
      (0 : ℝ) • (LeviCivita g).toFun (fun y => Y y) x :=
    (LeviCivita g).isCovariantDerivativeOn.smul_const 0 (Y.contMDiff.mdifferentiableAt (by simp))
  have hcX : (LeviCivita g).toFun ((0 : ℝ) • fun y => X y) x =
      (0 : ℝ) • (LeviCivita g).toFun (fun y => X y) x :=
    (LeviCivita g).isCovariantDerivativeOn.smul_const 0 (X.contMDiff.mdifferentiableAt (by simp))
  rw [← hXx, ← hYx, riemannOp_apply_smooth (LeviCivita g) X.contMDiff Y.contMDiff T.contMDiff,
    riemannSec_torsionFree_form (LeviCivita_torsion_eq_zero g)
      (X.contMDiff.mdifferentiableAt (by simp)) (Y.contMDiff.mdifferentiableAt (by simp)),
    hYZ, hXZ, hcY, hcX, hpar x, hpar x]
  simp

/-- **Parallel unit fields kill the signature density and the Pontryagin form.** If `g` carries a
parallel unit vector field (for instance the `∂ₜ` of a Riemannian product `dt² + h`), then
`L₁(g) ≡ 0` and `p₁(g) ≡ 0`. -/
theorem metricSignatureDensity4_eq_zero_of_parallel_unit
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (T : Cₛ^∞⟮𝓘(ℝ, Euclidean4); Euclidean4, (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _)⟯)
    (hpar : ∀ (z : M) (u : TangentSpace 𝓘(ℝ, Euclidean4) z),
      (LeviCivita g).toFun (fun y => T y) z u = 0)
    (hunit : ∀ z, g.inner z (T z) (T z) = 1) (x : M) :
    metricSignatureDensity4 g o x = 0 ∧ pontryaginFormAt g x = 0 := by
  have h3 : ∀ a b c, metricRm04At g x (vec4 a b (T x) c) = 0 := by
    intro a b c
    rw [DifferentialGeometry.PDE.RicciFlow.metricRm04At_inner]
    change g.inner x (riemannOp (LeviCivita g) x a b (T x)) c = 0
    rw [riemannOp_apply_parallel_eq_zero g T hpar x a b, map_zero, zero_apply]
  have hs := metricSignatureDensity4_eq_zero_of_rm04_third_unit g o x (T x) (hunit x) h3
  refine ⟨hs, ?_⟩
  rw [pontryaginFormAt_eq_smul_metricVolumeFormAt g o x, hs, mul_zero, zero_smul]

end IndexTheory
