/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.LaplacianLinearity
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection

/-! # Laplacian of a Gaussian of finitely many coordinates

For finitely many smooth functions `u i` and a centre `z`, the squared
coordinate distance `Q = ∑ i, (u i - z i)²` has gradient `∑ 2 (u i - z i) ∇u i`
and Laplacian `∑ (2 (u i - z i) Δu i + 2 |∇u i|²)`. The Laplacian of
`exp (α - c Q)` follows from the one-variable chain rule. This is the
multi-coordinate chain rule needed for Gaussian test functions of a
splitting map.
-/

set_option autoImplicit false
noncomputable section
open Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The squared Euclidean distance from the coordinate vector `u` to `z`. -/
def coordSqDist {k : ℕ} (u : Fin k → M → ℝ) (z : Fin k → ℝ) (y : M) : ℝ :=
  ∑ i, (u i y - z i) * (u i y - z i)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
theorem coordSqDist_eq_sum {k : ℕ} (u : Fin k → M → ℝ) (z : Fin k → ℝ) :
    coordSqDist u z = ∑ i, fun y => (u i y - z i) * (u i y - z i) := by
  funext y
  simp only [coordSqDist, Finset.sum_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem contMDiff_coordSqDist {k : ℕ} {u : Fin k → M → ℝ} (z : Fin k → ℝ) {n : WithTop ℕ∞}
    (hu : ∀ i, ContMDiff I 𝓘(ℝ) n (u i)) : ContMDiff I 𝓘(ℝ) n (coordSqDist u z) := by
  change ContMDiff I 𝓘(ℝ) n (fun y => ∑ i ∈ Finset.univ, (u i y - z i) * (u i y - z i))
  refine contMDiff_finsetSum fun i _ => ?_
  exact ((hu i).sub contMDiff_const).mul ((hu i).sub contMDiff_const)

/-- Gradient of the squared coordinate distance. -/
theorem gradientFun_coordSqDist (g : SmoothRiemannianMetric I M) {k : ℕ}
    {u : Fin k → M → ℝ} (z : Fin k → ℝ) {x : M}
    (hu : ∀ i, MDifferentiableAt I 𝓘(ℝ) (u i) x) :
    gradientFun g (coordSqDist u z) x =
      ∑ i, (2 * (u i x - z i)) • gradientFun g (u i) x := by
  rw [coordSqDist_eq_sum, gradientFun_sum g Finset.univ
    (f := fun i y => (u i y - z i) * (u i y - z i))
    (fun i _ => ((hu i).sub mdifferentiableAt_const).mul ((hu i).sub mdifferentiableAt_const))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv : MDifferentiableAt I 𝓘(ℝ) (fun y => u i y - z i) x :=
    (hu i).sub mdifferentiableAt_const
  rw [gradientFun_mul_self g hv,
    gradientFun_sub g (hu i) mdifferentiableAt_const, gradientFun_const, sub_zero]

/-- Laplacian of the squared coordinate distance. -/
theorem laplacian_coordSqDist (g : SmoothRiemannianMetric I M) {k : ℕ}
    {u : Fin k → M → ℝ} (z : Fin k → ℝ) (hu : ∀ i, ContMDiff I 𝓘(ℝ) 2 (u i)) (x : M) :
    laplacian (LeviCivita g) g (coordSqDist u z) x =
      ∑ i, (2 * (u i x - z i) * laplacian (LeviCivita g) g (u i) x +
        2 * g.inner x (gradientFun g (u i) x) (gradientFun g (u i) x)) := by
  have hd (i : Fin k) (y : M) : MDifferentiableAt I 𝓘(ℝ) (u i) y :=
    (hu i y).mdifferentiableAt (by norm_num)
  have hv (i : Fin k) : ContMDiff I 𝓘(ℝ) 2 (fun y => u i y - z i) :=
    (hu i).sub contMDiff_const
  have hvd (i : Fin k) (y : M) : MDifferentiableAt I 𝓘(ℝ) (fun y => u i y - z i) y :=
    (hv i y).mdifferentiableAt (by norm_num)
  have hvg (i : Fin k) : MDiffAt (T% fun y => gradientFun g (fun y => u i y - z i) y) x :=
    (gradientFun_contMDiffAt_one g (hv i x)).mdifferentiableAt one_ne_zero
  have hsq (i : Fin k) : ContMDiff I 𝓘(ℝ) 2
      (fun y => (u i y - z i) * (u i y - z i)) := (hv i).mul (hv i)
  have hsum := laplacian_finset_sum_at (LeviCivita g) g Finset.univ
    (f := fun i y => (u i y - z i) * (u i y - z i)) (x := x)
    (fun i _ => Eventually.of_forall fun y => (hsq i y).mdifferentiableAt (by norm_num))
    (fun i _ => (gradientFun_contMDiffAt_one g (hsq i x)).mdifferentiableAt one_ne_zero)
  change laplacian (LeviCivita g) g (fun y => ∑ i, (u i y - z i) * (u i y - z i)) x = _
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [laplacian_mul_at (LeviCivita g) g (Eventually.of_forall (hvd i))
    (Eventually.of_forall (hvd i)) (hvg i) (hvg i),
    laplacian_sub_const (LeviCivita g) g (z i) (hd i) x,
    gradientFun_sub g (hd i x) mdifferentiableAt_const, gradientFun_const, sub_zero]
  ring

omit [FiniteDimensional ℝ E] in
/-- Expansion of the inner product of two finite combinations. -/
theorem inner_sum_smul_sum_smul (g : SmoothRiemannianMetric I M) (x : M) {k : ℕ}
    (a b : Fin k → ℝ) (v : Fin k → TangentSpace I x) :
    g.inner x (∑ i, a i • v i) (∑ j, b j • v j) =
      ∑ i, ∑ j, a i * b j * g.inner x (v i) (v j) := by
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Laplacian of a Gaussian of the coordinates: for `Q = coordSqDist u z`,
`Δ exp (α - c Q) = exp (α - c Q) (-c ΔQ + c² |∇Q|²)`, fully expanded. -/
theorem laplacian_exp_sub_mul_coordSqDist (g : SmoothRiemannianMetric I M) {k : ℕ}
    {u : Fin k → M → ℝ} (z : Fin k → ℝ) (hu : ∀ i, ContMDiff I 𝓘(ℝ) 2 (u i))
    (α c : ℝ) (x : M) :
    laplacian (LeviCivita g) g (fun y => Real.exp (α - c * coordSqDist u z y)) x =
      Real.exp (α - c * coordSqDist u z x) *
        (-c * ∑ i, (2 * (u i x - z i) * laplacian (LeviCivita g) g (u i) x +
            2 * g.inner x (gradientFun g (u i) x) (gradientFun g (u i) x)) +
          c ^ 2 * ∑ i, ∑ j, 4 * (u i x - z i) * (u j x - z j) *
            g.inner x (gradientFun g (u i) x) (gradientFun g (u j) x)) := by
  have hQ := contMDiff_coordSqDist z hu
  have hd (i : Fin k) : MDifferentiableAt I 𝓘(ℝ) (u i) x :=
    (hu i x).mdifferentiableAt (by norm_num)
  let φ : ℝ → ℝ := fun q => Real.exp (α - c * q)
  have hφ (q : ℝ) : HasDerivAt φ (Real.exp (α - c * q) * (-c)) q := by
    have h := ((hasDerivAt_id q).const_mul c).const_sub α
    simpa only [mul_one, φ, id] using h.exp
  have hdφ : deriv φ = fun q => -c * Real.exp (α - c * q) := by
    funext q
    rw [(hφ q).deriv]
    ring
  have hφ2 (q : ℝ) : HasDerivAt (deriv φ) (c ^ 2 * Real.exp (α - c * q)) q := by
    rw [hdφ]
    convert (hφ q).const_mul (-c) using 1
    ring
  have hlap := laplacian_comp_at (LeviCivita g) g (phi := φ)
    (fun q => (hφ q).differentiableAt) (hφ2 (coordSqDist u z x)).differentiableAt
    (Eventually.of_forall fun y => (hQ y).mdifferentiableAt (by norm_num))
    ((gradientFun_contMDiffAt_one g (hQ x)).mdifferentiableAt one_ne_zero)
  change laplacian (LeviCivita g) g (fun y => φ (coordSqDist u z y)) x = _
  rw [hlap, (hφ2 _).deriv, hdφ, laplacian_coordSqDist g z hu x,
    gradientFun_coordSqDist g z hd, inner_sum_smul_sum_smul]
  have h4 : ∀ i j, 2 * (u i x - z i) * (2 * (u j x - z j)) *
      g.inner x (gradientFun g (u i) x) (gradientFun g (u j) x) =
      4 * (u i x - z i) * (u j x - z j) *
        g.inner x (gradientFun g (u i) x) (gradientFun g (u j) x) := fun i j => by ring
  simp only [h4]
  ring

end RicciFlow.Geometry.Operator
