import IndexTheory.Geometry.WhitneyFormRestriction
import IndexTheory.Geometry.SignatureComplex4

/-! # The graph of the squared signature operator in Whitney coordinates -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff BoundedContinuousFunction

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Whitney.Data E M) (K : Set M) [CompactSpace K]

local notation "FormsM" => DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 1 ×
  DifferentialForm 𝓘(ℝ, E) M 2 × DifferentialForm 𝓘(ℝ, E) M 3 × DifferentialForm 𝓘(ℝ, E) M 4

variable [FiniteDimensional ℝ E]

/-- The graph of the actual squared signature operator, restricted to the compact set. -/
def squaredSignatureGraph (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) :
    FormsM →ₗ[ℝ] ((K →ᵇ Whitney.FormFibre4 W.n) × (K →ᵇ Whitney.FormFibre4 W.n)) :=
  (W.formRestriction4 K).prod
    ((W.formRestriction4 K).comp ((signatureComplex4 g o).dirac.comp
      (signatureComplex4 g o).dirac))


end IndexTheory
