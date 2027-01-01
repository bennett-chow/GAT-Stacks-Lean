import IndexTheory.SpinCIndex.Applications.RoughDiracIndex4
import IndexTheory.SpinCIndex.Applications.IntegralComparison4

/-!
# Supplied-class integer formulas for the original completed Dirac families

The same full real pairing comparison and UNSQUARED reference curvature class
used by the smooth application give the integer formulas for the original
rough H1 and named H4 complex operators. The supplied class is not identified
here with the natural integral first Chern class. The natural comparison and
the positive componentwise calibration of the supplied fundamental class
remain separate inputs to the intended unconditional topological theorem.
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
open ProPublishedEnergySpacesConsumer ProSignatureCarrierConsumer
open DifferentialGeometry.DifferentialForm
open scoped TensorProduct

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩

local notation "I₄" => 𝓘(ℝ, Euclidean4)
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold I₄ ∞ M] [T2Space M] [CompactSpace M]

private local instance : SigmaCompactSpace M := inferInstance
private local instance : BoundarylessManifold I₄ M := inferInstance
private local instance : T2Space (TangentBundle I₄ M) := inferInstance

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable (g : SmoothRiemannianMetric I₄ M)
  {ι : Type*} (Q : MetricCoframeCover g ι)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt Euclidean4 (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
  {κ : Type*} {C : SpinCCocycle4 I₄ M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I₄ (I₄).tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
    (C.baseSet i))
  {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I₄ M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt Euclidean4 (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable
  (o : ManifoldOrientation I₄ M 4)
  (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
    (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1)
  (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
  (cL : Donaldson.IntegralH2 M)
  (Ψ : RealH2 M ≃ₗ[ℝ] deRhamCohomology (IM := I₄) (M := M) 2)
  (hΨ : ∀ x y, deRhamTwoFormPairing g o (Ψ x) (Ψ y) = realIntersection u x y)
  (hclass :
    let Aref := geometricForms g q hm hq
    let RAref := geometricForms_regularity g q hm hq
    Ψ ((1 : ℝ) ⊗ₜ[ℤ] cL) = closedFormToDeRham 2
      ⟨suppliedFirstChernForm g q hm hq Aref RAref,
        ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq Aref RAref⟩)

include o hvol Ψ hΨ hclass

/-- The full pairing comparison and the unsquared reference curvature class
give the integer formula for every original real H3 coefficient's complex H1
operator. No numerical index, Chern-square or signature identity is assumed. -/
theorem spinC_roughH1_dirac_index_intersection_of_real_comparison4
    (β : realH3Subspace Q ρ a b ha hb) :
    IsFredholm (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β) ∧
      8 * (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β).toLinearMap.index =
        Donaldson.intersectionForm u cL cL - integralSignature u := by
  have hsame := RoughH1DiracFamily4.positiveH1Dirac_same_index
    Q ρ a b ha hb q hm hq η c d hc hd β
  have href := spinC_dirac_index_intersection_of_real_comparison4
    g q hm hq (geometricForms g q hm hq)
    (DeterminantCurvatureVariation4.determinantCovariantDerivative_contMDiff
      _ g q (geometricForms_regularity g q hm hq))
    (fun _ _ _ => rfl) η c d hc hd o hvol u cL Ψ hΨ hclass
  exact ⟨RoughH1DiracFamily4.positiveH1Dirac_isFredholm
    Q ρ a b ha hb q hm hq η c d hc hd β,
    (congrArg (fun n : ℤ => 8 * n) hsame).trans href.2⟩

/-- The same supplied-class integer formula for the actual named H4→H3
complex Dirac operator. The class, pairing, orientation and supplied u are
unchanged by the original H4/H1 realization comparison. -/
theorem spinC_roughH4_dirac_index_intersection_of_real_comparison4
    (β : realH4Subspace Q ρ a b ha hb) :
    IsFredholm (RoughH4CompletedOperator4.positiveH4Dirac Q ρ a b ha hb q hm hq η c d hc hd β) ∧
      8 * (RoughH4CompletedOperator4.positiveH4Dirac Q ρ a b ha hb q hm hq η c d hc hd β).toLinearMap.index =
        Donaldson.intersectionForm u cL cL - integralSignature u := by
  have hsame := RoughH4NamedIndex4.positiveH4Dirac_fredholm_and_index
    Q ρ a b ha hb q hm hq η c d hc hd β
  have href := spinC_roughH1_dirac_index_intersection_of_real_comparison4
    g Q ρ a b ha hb q hm hq η c d hc hd o hvol u cL Ψ hΨ hclass
    (realToH3 Q ρ a b ha hb β)
  exact ⟨hsame.1, (congrArg (fun n : ℤ => 8 * n) hsame.2.1).trans href.2⟩

end IndexTheory.SpinCIndex.Applications
