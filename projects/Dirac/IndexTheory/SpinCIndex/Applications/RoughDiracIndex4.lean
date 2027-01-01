import IndexTheory.SpinCIndex.DiracIndex4
import IndexTheory.Index.RoughH4NamedIndex4

/-!
# The spin-c index formula for the original completed Dirac families

The coefficient and spinor Sobolev presentations are supplied separately and
retained exactly. The Pro's comparison theorems identify the genuine complex
indices with the original smooth reference operator. The curvature on the right
is that of the SAME determinant line's smooth reference connection; no smooth
curvature is attributed to an arbitrary Sobolev coefficient.

These are optional application exports. They neither construct integral Chern
classes nor assert the index of the real Seiberg–Witten deformation complex.
-/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open DifferentialGeometry.Geometry.Riemannian
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4 BundleDiracComposition4
open MetricComplexCotangent MetricCotangentH3Real MetricCotangentH4Real
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.Applications
open ProSuppliedConnectionConsumer ProPublishedChernWeilIndexConsumer
open ProPublishedEnergySpacesConsumer

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ R4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : SigmaCompactSpace M := inferInstance
private local instance : BoundarylessManifold I M := inferInstance
private local instance : T2Space (TangentBundle I M) := inferInstance

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable (g : SmoothRiemannianMetric I M)
  {ι : Type*} (Q : MetricCoframeCover g ι)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
  {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original complex H1 Dirac operator for every original real H3
coefficient is Fredholm and has the same-line smooth-reference curvature index.
The exact coefficient charts and spinor charts are retained. -/
theorem spinC_roughH1_dirac_index_integral4
    (β : realH3Subspace Q ρ a b ha hb)
    (o : ManifoldOrientation I M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1) :
    let Aref := geometricForms g q hm hq
    let RAref := geometricForms_regularity g q hm hq
    IsFredholm (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β) ∧
      ((RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β).toLinearMap.index : ℝ) =
        integralTopForm g o
          ((1 / 8 : ℝ) • DifferentialForm.wedge (suppliedFirstChernForm g q hm hq Aref RAref)
            (suppliedFirstChernForm g q hm hq Aref RAref) -
            (1 / 24 : ℝ) • metricPontryaginFourForm g) := by
  have hsame := RoughH1DiracFamily4.positiveH1Dirac_same_index
    Q ρ a b ha hb q hm hq η c d hc hd β
  have href := spinC_dirac_index_integral4 g q hm hq (geometricForms g q hm hq)
    (DeterminantCurvatureVariation4.determinantCovariantDerivative_contMDiff
      _ g q (geometricForms_regularity g q hm hq))
    (fun _ _ _ => rfl) η c d hc hd o hvol
  exact ⟨RoughH1DiracFamily4.positiveH1Dirac_isFredholm
    Q ρ a b ha hb q hm hq η c d hc hd β,
    (congrArg (fun n : ℤ => (n : ℝ)) hsame).trans href.2⟩

/-- The actual named complex H4→H3 Dirac operator for every original real H4
coefficient has the smooth-reference curvature index. This concerns the named
completed operator, rather than an existential replacement realization. -/
theorem spinC_roughH4_dirac_index_integral4
    (β : realH4Subspace Q ρ a b ha hb)
    (o : ManifoldOrientation I M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1) :
    let Aref := geometricForms g q hm hq
    let RAref := geometricForms_regularity g q hm hq
    IsFredholm (RoughH4CompletedOperator4.positiveH4Dirac Q ρ a b ha hb q hm hq η c d hc hd β) ∧
      ((RoughH4CompletedOperator4.positiveH4Dirac Q ρ a b ha hb q hm hq η c d hc hd β).toLinearMap.index : ℝ) =
        integralTopForm g o
          ((1 / 8 : ℝ) • DifferentialForm.wedge (suppliedFirstChernForm g q hm hq Aref RAref)
            (suppliedFirstChernForm g q hm hq Aref RAref) -
            (1 / 24 : ℝ) • metricPontryaginFourForm g) := by
  have hsame := RoughH4NamedIndex4.positiveH4Dirac_fredholm_and_index
    Q ρ a b ha hb q hm hq η c d hc hd β
  have href := spinC_roughH1_dirac_index_integral4
    g Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β) o hvol
  exact ⟨hsame.1, (congrArg (fun n : ℤ => (n : ℝ)) hsame.2.1).trans href.2⟩

end IndexTheory.SpinCIndex.Applications
