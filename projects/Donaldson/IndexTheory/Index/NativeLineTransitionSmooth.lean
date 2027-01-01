import IndexTheory.Index.BoundaryLineAtlas
import IndexTheory.Index.InteriorLineAtlas
import IndexTheory.Index.ActualRetainedAtlas

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.NativeLineTransitionSmooth
open Set Topology Bundle
open scoped ContDiff Manifold
open ActualRetainedAtlas FixedBoundaryModel
variable {A E F K : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  (f : A × E → F) (P : (A × E) →L[ℝ] K) (c : ℝ) (S : Set (A × E))
  [act : MulAction Circle S]
  (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
  (n : ℕ)
  [cs : ChartedSpace (Halfspace (EuclideanSpace ℝ (Fin n)))
    (UniversalCircleQuotient4.orbitQuotient act)]
  [IsManifold (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin n))) ∞
    (UniversalCircleQuotient4.orbitQuotient act)]
  (hboundary : ∀ b : BoundaryData f P c S act n, b.chart ∈ cs.atlas)
  (hinterior : ∀ i : InteriorData f S act n,
    PositiveHalfspaceChart.interiorChart i.chart ∈ cs.atlas)
  (hcover : ∀ x : UniversalCircleQuotient4.orbitQuotient act,
    (∃ b : BoundaryData f P c S act n, x ∈ b.quotientChart.source) ∨
    (∃ i : InteriorData f S act n, x ∈ i.quotientChart.source))

include ha hboundary hinterior hcover in
/-- Global smoothness of the actual physical phase cocycle on the native
retained quotient manifold, derived from both genuine analytic chart types.
The original all-point chart cover remains explicit for the geometric producer
to supply. No line bundle smoothness is assumed. -/
theorem transition_contMDiffOn (l m : E →L[ℂ] ℂ) :
    ContMDiffOn (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin n))) 𝓘(ℝ,ℂ) ∞
      (fun x => ((CircleCoordinateBundle.transition (PhysicalPrincipalBundle.coordinate S (0:E)) l m x : Circle) : ℂ))
      (CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S (0:E)) l ∩
        CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S (0:E)) m) := by
  intro x hx
  rcases hcover x with ⟨b,hb⟩ | ⟨i,hi⟩
  · exact (BoundaryLineAtlas.transition_contMDiffAt b.data ha b.quotientChart b.spec
      b.coordinates (hboundary b) l m x hb hx.1 hx.2).contMDiffWithinAt
  · exact (InteriorLineAtlas.transition_contMDiffAt i.data ha i.quotientChart i.spec
      i.coordinates (hinterior i) l m x hi hx.1 hx.2).contMDiffWithinAt

end IndexTheory.Index.NativeLineTransitionSmooth
#lint- only unusedArguments simpNF synTaut
