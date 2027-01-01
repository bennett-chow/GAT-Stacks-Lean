import IndexTheory.SpinCIndex.Applications.IntegralComparison4
import IndexTheory.SpinCIndex.Applications.IntegralPairingExtension4

/-!
# Integer index transport from comparisons on original integral classes

This remains conditional on the natural topology producers. It reduces the
full real-pairing proof to its canonical integral generators, and uses the
unsquared curvature image only at the same line's reference connection.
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

/-- Pairing comparison on ALL integral classes and the UNSQUARED reference
Chern image give the original complex index formula. Scalar extension supplies
the full real comparison; same-line transgression retains arbitrary supplied A.
Natural c1, the natural comparison and supplied-u calibration remain open. -/
theorem spinC_dirac_index_intersection_of_integral_pairing4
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
    (hIntegral : ∀ x y : Donaldson.IntegralH2 M,
      deRhamTwoFormPairing g o (Ψ ((1 : ℝ) ⊗ₜ[ℤ] x)) (Ψ ((1 : ℝ) ⊗ₜ[ℤ] y)) =
        (Donaldson.intersectionForm u x y : ℝ))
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
  have hΨ := deRham_pairing_eq_of_integral_pairing4 g o u Ψ.toLinearMap hIntegral
  exact spinC_dirac_index_intersection_of_reference_comparison4
    g q hm hq A hA hLC ρ a b ha hb o hvol u cL Ψ hΨ hrefclass

end IndexTheory.SpinCIndex.Applications
