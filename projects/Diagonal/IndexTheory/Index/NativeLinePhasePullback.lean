import IndexTheory.Index.NativeLineTransitionSmooth
import IndexTheory.Index.BoundaryLineAtlas
import IndexTheory.Index.InteriorLineAtlas
import IndexTheory.Index.ActualRetainedAtlas
import IndexTheory.Index.NativeAtlasSmoothTransport

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.NativeLinePhasePullback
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
  {Y : Type*} [TopologicalSpace Y]
  (e : UniversalCircleQuotient4.orbitQuotient act ≃ₜ Y)
  [cs : ChartedSpace (Halfspace (EuclideanSpace ℝ (Fin n))) Y]
  [hm : IsManifold (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin n))) ∞ Y]
  (hboundary : ∀ b : BoundaryData f P c S act n, ChartDomainTransport.transport e b.chart ∈ cs.atlas)
  (hinterior : ∀ i : InteriorData f S act n,
    ChartDomainTransport.transport e (PositiveHalfspaceChart.interiorChart i.chart) ∈ cs.atlas)
  (hcover : ∀ x : UniversalCircleQuotient4.orbitQuotient act,
    (∃ b : BoundaryData f P c S act n, x ∈ b.quotientChart.source) ∨
    (∃ i : InteriorData f S act n, x ∈ i.quotientChart.source))

include ha hboundary hinterior hcover in
/-- The actual scalar transition is smooth on the original native quotient
image, with the exact transported atlas and exact inverse homeomorphism. -/
theorem transition_contMDiffOn (l m : E →L[ℂ] ℂ) :
    ContMDiffOn (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin n))) 𝓘(ℝ,ℂ) ∞
      (fun y => ((CircleCoordinateBundle.transition (PhysicalPrincipalBundle.coordinate S (0:E)) l m (e.symm y) : Circle) : ℂ))
      (e.symm ⁻¹' (CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S (0:E)) l ∩
        CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S (0:E)) m)) := by
  let cQ := NativeAtlasTransport.chartedSpace cs e.symm
  let := cQ
  let := NativeAtlasTransport.isManifold (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin n))) cs hm e.symm
  have hb : ∀ b : BoundaryData f P c S act n, b.chart ∈ cQ.atlas := by
    intro b
    have h := NativeAtlasTransport.mem_atlas cs e.symm _ (hboundary b)
    simpa only [NativeAtlasSmoothTransport.cancel] using h
  have hi : ∀ i : InteriorData f S act n,
      PositiveHalfspaceChart.interiorChart i.chart ∈ cQ.atlas := by
    intro i
    have h := NativeAtlasTransport.mem_atlas cs e.symm _ (hinterior i)
    simpa only [NativeAtlasSmoothTransport.cancel] using h
  have hs := NativeLineTransitionSmooth.transition_contMDiffOn f P c S ha n hb hi hcover l m
  have he := NativeAtlasSmoothTransport.contMDiff
    (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin n))) cs hm e.symm
  exact hs.comp he.contMDiffOn (fun _ hx => hx)
end IndexTheory.Index.NativeLinePhasePullback
#lint- only unusedArguments simpNF synTaut
