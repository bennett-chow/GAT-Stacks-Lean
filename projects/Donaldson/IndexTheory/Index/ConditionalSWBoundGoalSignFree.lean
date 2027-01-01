import IndexTheory.Index.ConditionalSWBoundGoalCanonical
import Mathlib.Tactic.Linter

/-!
# `DonaldsonGoal` with the reference-curvature image required only up to sign

The integral class `DeterminantIntegralClass4.firstChernClass C` is normalized against a local
generator of the fibre `ℂ` that comes from `Exists.choose`. So it equals `ε · c₁(det)` for a sign
`ε` that nothing in the sources determines, and the named input R1,
`realImage C = [suppliedFirstChernForm]`, holds only when `ε = 1`.

This file removes that dependence. The index formula `8 · index = Q(c₁ C, c₁ C) + rank` also
follows from `-realImage C = [suppliedFirstChernForm]`: apply the owner index theorem to the class
`-c₁ C` and use `Q(-c, -c) = Q(c, c)`. Hence:
- `original_determinant_negative_index_of_signed_image`: the index formula from R1 up to sign;
- `NamedSWInputsSignFree`: `NamedSWInputs` with R1 replaced by
  `realImage C = [ω] ∨ -realImage C = [ω]`;
- `donaldsonGoal_of_sign_free_inputs`: `DonaldsonGoal` from these inputs at the canonical
  orientation.

`allNamedSWInputsSignFree_of_canonical` confirms that this is a weakening of
`AllNamedSWInputsCanonical`.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Bundle DifferentialGeometry Set ContinuousLinearMap
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open IndexTheory.Analysis
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.ConditionalSWBoundGoalSignFree
open IndexTheory IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open ProSuppliedConnectionConsumer ProPublishedChernWeilIndexConsumer
open ProPublishedEnergySpacesConsumer
open ProSignatureCarrierConsumer
open DifferentialGeometry.DifferentialForm
open IndexTheory.SpinCIndex.NaturalIntegralPairing4 IndexTheory.SpinCIndex.IntegralSignatureCalibration4
open IntegralTangentChartOrientation4
open ConditionalSWBoundGoalCanonical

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

variable [SimplyConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The index formula from the reference-curvature image up to sign.** If the real image of
`c₁ C` is plus or minus the class of the reference Chern form, then
`8 · index = Q(c₁ C, c₁ C) + rank`. In the minus case the owner theorem is applied to `-c₁ C`. -/
theorem original_determinant_negative_index_of_signed_image
    (g : SmoothRiemannianMetric I₄ M)
    {ι : Type*} {C : SpinCCocycle4 I₄ M ι}
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
      (C.baseSet i))
    (A : SpinCConnectionForms4 C)
    (hA : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞)
    (hLC : ∀ i, ∀ x ∈ C.baseSet i,
      A.tangentForm i x = (BundleDiracComposition4.geometricForms g q hm hq).tangentForm i x)
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt Euclidean4 (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (o : ManifoldOrientation I₄ M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1)
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u))
    (hcal : IntegralTangentChartCalibration4 o u)
    (hrefimage :
      let Aref := BundleDiracComposition4.geometricForms g q hm hq
      let RAref := BundleDiracComposition4.geometricForms_regularity g q hm hq
      Or (Spin4.DeterminantDeRhamImage4.realImage C =
        closedFormToDeRham 2 ⟨suppliedFirstChernForm g q hm hq Aref RAref,
          ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq Aref RAref⟩)
      (-Spin4.DeterminantDeRhamImage4.realImage C =
        closedFormToDeRham 2 ⟨suppliedFirstChernForm g q hm hq Aref RAref,
          ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq Aref RAref⟩)) :
    let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
      g q A hm hq hA hLC
    IsFredholm (positiveH1Dirac C A g q hm RA ρ a b ha hb) ∧
      8 * (positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index =
        Donaldson.intersectionForm u (Spin4.DeterminantIntegralClass4.firstChernClass C)
          (Spin4.DeterminantIntegralClass4.firstChernClass C) +
          (Module.finrank ℤ (Donaldson.IntegralH2 M) : ℤ) := by
  rcases hrefimage with hpos | hminus
  · exact OriginalDeterminantNegativeIndex4.original_determinant_negative_index
      g q hm hq A hA hLC ρ a b ha hb o hvol u hu hneg hcal hpos
  · have hi := IndexTheory.SpinCIndex.Applications.spinC_dirac_index_intersection_of_natural_reference_image4
      g q hm hq A hA hLC ρ a b ha hb o hvol u
        (-Spin4.DeterminantIntegralClass4.firstChernClass C) hcal
        (by rw [TensorProduct.tmul_neg, map_neg,
          ← Spin4.DeterminantDeRhamImage4.realImage_coefficient C, ← map_neg, hminus])
    have hQ : ∀ x : Donaldson.IntegralH2 M,
        Donaldson.intersectionForm u (-x) (-x) = Donaldson.intersectionForm u x x := fun x => by
      rw [LinearMap.map_neg₂, map_neg, neg_neg]
    refine ⟨hi.1, ?_⟩
    have hn := hi.2.2
    rw [OriginalNegativeIntersection4.original_signature u hu hneg, sub_neg_eq_add,
      hQ (Spin4.DeterminantIntegralClass4.firstChernClass C)] at hn
    exact hn

/-- `NamedSWInputs` with the reference-curvature image R1 required only up to sign. -/
def NamedSWInputsSignFree (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (o : ManifoldOrientation I₄ M 4) : Prop :=
  ∀ c : Donaldson.IntegralH2 M, Donaldson.IsCharacteristic (Donaldson.intersectionForm u) c →
    ∃ (g : SmoothRiemannianMetric I₄ M) (ι : Type) (C : SpinCCocycle4 I₄ M ι)
      (q : ι → ∀ x : M, MetricTangentCoframe g x)
      (hm : MatchesMetricCoframes (C := C) g q)
      (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
        (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
        (C.baseSet i))
      (J : Type) (_ : Fintype J) (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
      (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt Euclidean4 (a j)).source)
      (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
      (κ : Type) (Qc : MetricComplexCotangent.MetricCoframeCover g κ)
      (J₀ : Type) (_ : Fintype J₀) (σ : SmoothPartitionOfUnity J₀ I₄ M Set.univ) (a₀ b₀ : J₀ → M)
      (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt Euclidean4 (a₀ j)).source)
      (hb₀ : ∀ j, tsupport (σ j) ⊆
        (trivializationAt MetricComplexCotangent.C4 Qc.complexCore.Fiber (b₀ j)).baseSet),
      And (Spin4.DeterminantIntegralClass4.firstChernClass C = c)
      (And (∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
        (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1)
      (And (let Aref := BundleDiracComposition4.geometricForms g q hm hq
       let RAref := BundleDiracComposition4.geometricForms_regularity g q hm hq
       Or (Spin4.DeterminantDeRhamImage4.realImage C =
        closedFormToDeRham 2 ⟨suppliedFirstChernForm g q hm hq Aref RAref,
          ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq Aref RAref⟩)
       (-Spin4.DeterminantDeRhamImage4.realImage C =
        closedFormToDeRham 2 ⟨suppliedFirstChernForm g q hm hq Aref RAref,
          ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq Aref RAref⟩))
      (LiteralSWInputs4.literalS02S03S06 C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀)))

omit [SimplyConnectedSpace M] in
/-- The named inputs give the sign-free named inputs. -/
theorem namedSWInputsSignFree_of_named
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (o : ManifoldOrientation I₄ M 4) (h : ConditionalSWBoundGoal.NamedSWInputs u o) :
    NamedSWInputsSignFree u o := by
  intro c hc
  obtain ⟨g, ι, C, q, hm, hq, J, hJ, ρ, a, b, ha, hb, κ, Qc, J₀, hJ₀, σ, a₀, b₀, ha₀, hb₀,
    hchern, hvol, himage, hinputs⟩ := h c hc
  exact ⟨g, ι, C, q, hm, hq, J, hJ, ρ, a, b, ha, hb, κ, Qc, J₀, hJ₀, σ, a₀, b₀, ha₀, hb₀,
    hchern, hvol, Or.inl himage, hinputs⟩

/-- **The SW index bound from the sign-free named inputs at the canonical orientation.** -/
theorem swIndexBound_of_sign_free_inputs
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u))
    (h : NamedSWInputsSignFree u (canonicalOrientation u hu hneg)) :
    Donaldson.SWIndexBound (Donaldson.intersectionForm u) := by
  have hcal := (canonicalOrientation_spec u hu hneg).1
  intro c hc
  obtain ⟨g, ι, C, q, hm, hq, J, hJ, ρ, a, b, ha, hb, κ, Qc, J₀, hJ₀, σ, a₀, b₀, ha₀, hb₀,
    hchern, hvol, himage, hinputs⟩ := h c hc
  have hA := DeterminantCurvatureVariation4.determinantCovariantDerivative_contMDiff
    (BundleDiracComposition4.geometricForms g q hm hq) g q
    (BundleDiracComposition4.geometricForms_regularity g q hm hq)
  have h8 := (original_determinant_negative_index_of_signed_image g q hm hq
    (BundleDiracComposition4.geometricForms g q hm hq) hA (fun _ _ _ => rfl) ρ a b ha hb
    (canonicalOrientation u hu hneg) hvol u hu hneg hcal himage).2
  rw [hchern] at h8
  exact ⟨_, h8, LiteralSWInputs4.literal_index_nonpos_of_inputs C g q hm hq ρ a b ha hb Qc σ a₀ b₀
    ha₀ hb₀ hinputs⟩

/-- The sign-free named inputs at the canonical orientation, on every relevant manifold. -/
def AllNamedSWInputsSignFree : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X]
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 X)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u)),
    NamedSWInputsSignFree u (canonicalOrientation u hu hneg)

/-- The canonical named inputs give the sign-free ones. -/
theorem allNamedSWInputsSignFree_of_canonical (h : AllNamedSWInputsCanonical) :
    AllNamedSWInputsSignFree := fun X _ _ _ _ _ _ u hu hneg =>
  namedSWInputsSignFree_of_named u _ (h X u hu hneg)

/-- **`SWBoundGoal` from the sign-free named inputs.** -/
theorem swBoundGoal_of_sign_free_inputs (h : AllNamedSWInputsSignFree) :
    Donaldson.SWBoundGoal := by
  intro X _ _ _ _ _ _ u hu hneg
  exact swIndexBound_of_sign_free_inputs u hu hneg (h X u hu hneg)

/-- **The original `DonaldsonGoal` from the sign-free named inputs at the canonical
orientation.** -/
theorem donaldsonGoal_of_sign_free_inputs (h : AllNamedSWInputsSignFree) :
    Donaldson.DonaldsonGoal :=
  Donaldson.donaldsonGoal_of_SW_and_Elkies (swBoundGoal_of_sign_free_inputs h)
    (Donaldson.elkies_of_latticePoisson Donaldson.latticePoissonStatement)

end IndexTheory.Index.ConditionalSWBoundGoalSignFree
#lint- only unusedArguments simpNF checkType synTaut
