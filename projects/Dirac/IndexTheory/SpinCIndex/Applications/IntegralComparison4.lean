import IndexTheory.SpinCIndex.DiracDeRhamIndex4
import IndexTheory.SpinCIndex.Applications.RealPairingComparison4

/-!
# Conditional supplied-class index transport through a full real comparison

This application interface exposes the remaining geometric comparisons as an
actual linear equivalence, equality of the entire pairings, and the image of
the supplied integral class. It assumes no numerical index or signature formula.

The class cL is a parameter. Identifying it with the independently constructed
integral Chern class of the SAME determinant line, and producing the natural
comparison calibrated to the supplied u, remain separate Pro-owned work.
Equality of real images cannot distinguish torsion and is not that identity.
This is not the reserved unconditional spinC_dirac_index_intersection4 theorem.
-/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open IndexTheory.Analysis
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
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩

local notation "I₄" => 𝓘(ℝ, Euclidean4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold I₄ ∞ M] [T2Space M] [CompactSpace M]

private local instance : SigmaCompactSpace M := inferInstance
private local instance : BoundarylessManifold I₄ M := inferInstance
private local instance : T2Space (TangentBundle I₄ M) := inferInstance

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable (g : SmoothRiemannianMetric I₄ M)
  {ι : Type*} {C : SpinCCocycle4 I₄ M ι}
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
    (C.baseSet i))
  (A : SpinCConnectionForms4 C)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable
  (hA : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞)
  (hLC : ∀ i, ∀ x ∈ C.baseSet i,
    A.tangentForm i x = (BundleDiracComposition4.geometricForms g q hm hq).tangentForm i x)

open ProSignatureCarrierConsumer
open DifferentialGeometry.DifferentialForm
open scoped TensorProduct

/-- A full real cohomology/pairing comparison and the image of a supplied
integral class give the SAME original complex index and supplied-u integer
formula. This theorem does not construct the integral determinant Chern class,
prove the comparison, or certify that the supplied class is c1(L). -/
theorem spinC_dirac_index_intersection_of_real_comparison4
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt Euclidean4 (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (o : ManifoldOrientation I₄ M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1)
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (cL : Donaldson.IntegralH2 M)
    (Ψ : RealH2 M ≃ₗ[ℝ] deRhamCohomology (IM := I₄) (M := M) 2)
    (hΨ : ∀ a b, deRhamTwoFormPairing g o (Ψ a) (Ψ b) = realIntersection u a b)
    (hclass :
      let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
        g q A hm hq hA hLC
      Ψ ((1 : ℝ) ⊗ₜ[ℤ] cL) = closedFormToDeRham 2
        ⟨suppliedFirstChernForm g q hm hq A RA,
          ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq A RA⟩) :
    let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
      g q A hm hq hA hLC
    IsFredholm (positiveH1Dirac C A g q hm RA ρ a b ha hb) ∧
      8 * (positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index =
        Donaldson.intersectionForm u cL cL - integralSignature u := by
  let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
    g q A hm hq hA hLC
  let α := closedFormToDeRham 2
    ⟨suppliedFirstChernForm g q hm hq A RA,
      ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq A RA⟩
  have hc : Ψ ((1 : ℝ) ⊗ₜ[ℤ] cL) = α := hclass
  have hgeometry := realIntersection_geometry_of_deRham_comparison g o u Ψ hΨ
  have hsquare : deRhamTwoFormPairing g o α α = (Donaldson.intersectionForm u cL cL : ℝ) := by
    rw [← hc, hΨ, realIntersection_tmul]
    simp only [mul_one]
  have hsignature := hgeometry.2.2.2
  have hk := spinC_dirac_index_deRham4 g q hm hq A hA hLC ρ a b ha hb o hvol
  change (8 : ℝ) * ((positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index : ℝ) =
    deRhamTwoFormPairing g o α α -
      ((sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ)) at hk
  have hreal := hk.trans (congrArg₂ (fun x y : ℝ => x - y) hsquare hsignature.symm)
  refine ⟨(spinC_dirac_index_integral4 g q hm hq A hA hLC ρ a b ha hb o hvol).1, ?_⟩
  apply Int.cast_injective (α := ℝ)
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using hreal

/-- The remaining unsquared integral Chern comparison need only be proved for
the original smooth reference connection. Its known de Rham class independence
then gives the integer formula for every supplied smooth determinant connection
with the same Levi–Civita tangent component and the same original H1 carrier. -/
theorem spinC_dirac_index_intersection_of_reference_comparison4
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt Euclidean4 (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (o : ManifoldOrientation I₄ M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1)
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (cL : Donaldson.IntegralH2 M)
    (Ψ : RealH2 M ≃ₗ[ℝ] deRhamCohomology (IM := I₄) (M := M) 2)
    (hΨ : ∀ a b, deRhamTwoFormPairing g o (Ψ a) (Ψ b) = realIntersection u a b)
    (hrefclass :
      let Aref := BundleDiracComposition4.geometricForms g q hm hq
      let RAref := BundleDiracComposition4.geometricForms_regularity g q hm hq
      Ψ ((1 : ℝ) ⊗ₜ[ℤ] cL) = closedFormToDeRham 2
        ⟨suppliedFirstChernForm g q hm hq Aref RAref,
          ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq Aref RAref⟩) :
    let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
      g q A hm hq hA hLC
    IsFredholm (positiveH1Dirac C A g q hm RA ρ a b ha hb) ∧
      8 * (positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index =
        Donaldson.intersectionForm u cL cL - integralSignature u := by
  let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
    g q A hm hq hA hLC
  have hsame := ProSuppliedCurvatureClassConsumer.suppliedFirstChernForm_deRham_eq
    g q hm hq (BundleDiracComposition4.geometricForms g q hm hq) A
    (BundleDiracComposition4.geometricForms_regularity g q hm hq) RA
  exact spinC_dirac_index_intersection_of_real_comparison4
    g q hm hq A hA hLC ρ a b ha hb o hvol u cL Ψ hΨ (hrefclass.trans hsame)

end IndexTheory.SpinCIndex.Applications
