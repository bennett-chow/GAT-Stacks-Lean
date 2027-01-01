import SpinCIndex.evidence.ProPublishedH1CoreConsumer
import SpinCIndex.evidence.ProPeetreEnergyConsumer
import IndexTheory.SpinCIndex.EnergyGenerator

/-! Actual original chiral L² heat semigroups, with all energy inputs produced
from the published H¹ geometry. No smooth eigenvector or H⁴ input is used.
This constructs Hilbert-space heat evolution, not yet a smooth section kernel. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology NNReal
namespace IndexTheory.SpinCIndex.ProPublishedH1HeatConsumer

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [BoundarylessManifold I M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ k, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q k y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet k))
  (β : SmoothRealOneForm (I := I) (M := M))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ k, tsupport (ρ k) ⊆ (chartAt H (a k)).source)
  (hb : ∀ k, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (b k)))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : CompleteSpace (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance : CompleteSpace (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb

private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
open IndexTheory.SpinCIndex.ProPublishedH1CoreConsumer
open IndexTheory.SpinCIndex.ProPeetreEnergyConsumer

/-- Shifted quadratic coercivity for BOTH actual original H¹ Dirac maps,
proved from Pro's uniform Peetre estimate for each smooth determinant variation. -/
theorem actualH1_coercive :
    (∃ c : ℝ, 0 < c ∧ ∀ u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      c * ‖u‖ ^ 2 ≤ ‖inclusion I g ρ a b ha hb u‖ ^ 2 +
        ‖positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u‖ ^ 2) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      c * ‖u‖ ^ 2 ≤ ‖inclusion I g ρ a b ha hb u‖ ^ 2 +
        ‖negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u‖ ^ 2) := by
  have h := PerturbedPeetre4.exists_perturbed_H1_Peetre (C := C) g q hm hq β ρ a b ha hb
  rcases h with ⟨B, hB, hp, hn⟩
  constructor
  · exact shifted_energy_coercive_of_peetre (𝕜 := ℂ)
      (V := H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (H := PositiveL2Space C g) (F := NegativeL2Space C g)
      (inclusion I g ρ a b ha hb) (positiveH1Dirac C _ g q hm _ ρ a b ha hb) B hB hp
  · exact shifted_energy_coercive_of_peetre (𝕜 := ℂ)
      (V := H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (H := NegativeL2Space C g) (F := PositiveL2Space C g)
      (inclusion I g ρ a b ha hb) (negativeH1Dirac C _ g q hm _ ρ a b ha hb) B hB hn
/-- The actual positive L² heat family of the SAME geometric H¹ Dirac map. -/
def actualPositiveHeat (t : ℝ≥0) : PositiveL2Space C g →L[ℂ] PositiveL2Space C g :=
  energyHeat (𝕜 := ℂ) (V := H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (H := PositiveL2Space C g) (F := NegativeL2Space C g)
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
    (actualH1_coercive g q hm hq β ρ a b ha hb).1
    (HermitianSectionRellich.isCompactOperator_inclusion I g ρ a b ha hb)
    (denseRange_inclusion I g ρ a b ha hb) t

/-- Identity, semigroup, contraction, strong continuity and positivity of
this same original positive heat family, including time zero. -/
theorem actualPositiveHeat_properties :
    actualPositiveHeat g q hm hq β ρ a b ha hb 0 = ContinuousLinearMap.id ℂ (PositiveL2Space C g) ∧
    (∀ t s : ℝ≥0, actualPositiveHeat g q hm hq β ρ a b ha hb (t + s) =
      (actualPositiveHeat g q hm hq β ρ a b ha hb t).comp (actualPositiveHeat g q hm hq β ρ a b ha hb s)) ∧
    (∀ t : ℝ≥0, ‖actualPositiveHeat g q hm hq β ρ a b ha hb t‖ ≤ 1) ∧
    (∀ u : PositiveL2Space C g, Continuous (fun t : ℝ≥0 => actualPositiveHeat g q hm hq β ρ a b ha hb t u)) ∧
    (∀ t : ℝ≥0, (actualPositiveHeat g q hm hq β ρ a b ha hb t).IsPositive) := by
  exact ⟨energyHeat_zero _ _ _ _ _, energyHeat_add _ _ _ _ _,
    energyHeat_norm_le _ _ _ _ _, energyHeat_continuous _ _ _ _ _,
    energyHeat_isPositive _ _ _ _ _⟩

/-- The actual negative L² heat family of the SAME geometric H¹ Dirac map. -/
def actualNegativeHeat (t : ℝ≥0) : NegativeL2Space C g →L[ℂ] NegativeL2Space C g :=
  energyHeat (𝕜 := ℂ) (V := H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (H := NegativeL2Space C g) (F := PositiveL2Space C g)
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
    (actualH1_coercive g q hm hq β ρ a b ha hb).2
    (HermitianSectionRellich.isCompactOperator_inclusion I g ρ a b ha hb)
    (denseRange_inclusion I g ρ a b ha hb) t

/-- Identity, semigroup, contraction, strong continuity and positivity of
this same original negative heat family, including time zero. -/
theorem actualNegativeHeat_properties :
    actualNegativeHeat g q hm hq β ρ a b ha hb 0 = ContinuousLinearMap.id ℂ (NegativeL2Space C g) ∧
    (∀ t s : ℝ≥0, actualNegativeHeat g q hm hq β ρ a b ha hb (t + s) =
      (actualNegativeHeat g q hm hq β ρ a b ha hb t).comp (actualNegativeHeat g q hm hq β ρ a b ha hb s)) ∧
    (∀ t : ℝ≥0, ‖actualNegativeHeat g q hm hq β ρ a b ha hb t‖ ≤ 1) ∧
    (∀ u : NegativeL2Space C g, Continuous (fun t : ℝ≥0 => actualNegativeHeat g q hm hq β ρ a b ha hb t u)) ∧
    (∀ t : ℝ≥0, (actualNegativeHeat g q hm hq β ρ a b ha hb t).IsPositive) := by
  exact ⟨energyHeat_zero _ _ _ _ _, energyHeat_add _ _ _ _ _,
    energyHeat_norm_le _ _ _ _ _, energyHeat_continuous _ _ _ _ _,
    energyHeat_isPositive _ _ _ _ _⟩

#check @actualH1_coercive
#print axioms actualH1_coercive
#check @actualPositiveHeat
#print axioms actualPositiveHeat
#check @actualPositiveHeat_properties
#print axioms actualPositiveHeat_properties
#check @actualNegativeHeat
#print axioms actualNegativeHeat
#check @actualNegativeHeat_properties
#print axioms actualNegativeHeat_properties

#print actualPositiveHeat
#print actualNegativeHeat

end IndexTheory.SpinCIndex.ProPublishedH1HeatConsumer
