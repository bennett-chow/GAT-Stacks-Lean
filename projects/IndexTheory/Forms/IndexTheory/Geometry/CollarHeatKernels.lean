import IndexTheory.Geometry.CollarCylinderH4Weighted

/-! # Weighted collar kernels and their cutoff residuals -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.B08
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  (W : Whitney.Data E M)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (Y × ℝ) M ∞)
  (C Cu : ℝ → M → M → (Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n))
  (Pr : M → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n)
  (ψ ϕ : ℝ → ℝ) (K : Set M)

/-- The collar summand of the Levi parametrix, restricted to the compact domain. -/
def collarKernel (t : ℝ) (x y : K) :
    Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n :=
  (Collar.neckWeight c ψ x * Collar.neckWeight c ϕ y) • (C t x y).comp (Pr y)

/-- The cutoff commutator residual, with the sign used in
`∂t Q = R − D²Q`, restricted to the compact domain. -/
def collarResidual (t : ℝ) (x y : K) :
    Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n :=
  -((Collar.neckWeight c (deriv (deriv ψ)) x * Collar.neckWeight c ϕ y) •
      (C t x y).comp (Pr y) +
    (Collar.neckWeight c (fun u => 2 * deriv ψ u) x * Collar.neckWeight c ϕ y) •
      (Cu t x y).comp (Pr y))

end IndexTheory.B08
