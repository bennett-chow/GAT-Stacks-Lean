import Continuation.SignatureHarmonicSurjectivity.Exact
import Continuation.SignatureInhomogeneousHodge.Green
import Continuation.SignatureSmoothTensorRepresentation.Global

/-! Global Hodge regularity and existence of harmonic representatives in de Rham degree two. -/
noncomputable section
open Bundle Set TopologicalSpace MeasureTheory DifferentialGeometry Manifold
open DifferentialGeometry.DifferentialForm IndexTheory.Analysis
open scoped Manifold ContDiff

namespace IndexTheory
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- A native closed-domain solution with smooth Hodge Laplacian comes from a global smooth
two-form, with equality in the original alternating L² space. -/
theorem exists_smoothForm_of_smooth_hodgeLaplacianTwoFormL2 (g : SmoothRiemannianMetric I M)
    (u : (hodgeLaplacianTwoFormL2 g).domain) (s : DifferentialForm I M 2)
    (hs : hodgeLaplacianTwoFormL2 g u = smoothFormToAlternatingL2 g 2 s) :
    ∃ β : DifferentialForm I M 2,
      smoothFormToAlternatingL2 g 2 β = (u : (tensorL2AlternatingProjection g 2).range) := by
  apply exists_smoothForm_of_all_local_smooth_observations g
  intro a K hK ha Ω V hΩ hV hVΩ Q
  exact exists_smooth_hodgeDomain_observation_of_smooth_source g u a hK ha Ω hΩ s hs V hV hVΩ Q

/-- The native Green solution of any smooth two-form has a global smooth representative
in the original alternating L² space. -/
theorem exists_smoothForm_twoFormCurvatureGreen (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 2) :
    ∃ β : DifferentialForm I M 2, smoothFormToAlternatingL2 g 2 β =
      twoFormCurvatureGreen g (smoothFormToAlternatingL2 g 2 α) := by
  apply exists_smoothForm_of_all_local_smooth_observations g
  intro a K hK ha Ω V hΩ hV hVΩ Q
  exact exists_smooth_hodgeGreen_observation g α Q a hK ha Ω V hΩ hV hVΩ

/-- Every degree-two de Rham class has a genuine smooth harmonic two-form representative. -/
theorem harmonicTwoFormToDeRham_surjective
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    Function.Surjective (harmonicTwoFormToDeRham g o) :=
  harmonicTwoFormToDeRham_surjective_of_smooth_green g o fun α =>
    exists_smoothForm_twoFormCurvatureGreen g α

/-- Sending a smooth harmonic two-form to its de Rham class is a real linear equivalence. -/
def harmonicTwoFormDeRhamEquiv (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    (metricHodgeLaplacianTwoForm g o).ker ≃ₗ[ℝ] deRhamCohomology (IM := I) (M := M) 2 :=
  LinearEquiv.ofBijective (harmonicTwoFormToDeRham g o)
    ⟨harmonicTwoFormToDeRham_injective g o, harmonicTwoFormToDeRham_surjective g o⟩

@[simp] theorem harmonicTwoFormDeRhamEquiv_apply (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : (metricHodgeLaplacianTwoForm g o).ker) :
    harmonicTwoFormDeRhamEquiv g o α = harmonicTwoFormToDeRham g o α := rfl

end IndexTheory
