import SpinCIndex.evidence.ProPublishedSobolevResolventConsumer

/-! Named original energy eigenbases and their unchanged resolvent equations.
These expose the actual spectra for subsequent trace and kernel consumers. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedEnergySpectrumConsumer

section Geometry

private local instance cached0 : NormedAddCommGroup positiveSpinors := inferInstance
private local instance cached1 : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance cached2 : NormedSpace ℝ positiveSpinors := inferInstance
private local instance cached3 : NormedAddCommGroup negativeSpinors := inferInstance
private local instance cached4 : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance cached5 : NormedSpace ℝ negativeSpinors := inferInstance

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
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

private local instance cached6 : MeasurableSpace M := borel M
private local instance cached7 : BorelSpace M := ⟨rfl⟩

private local instance cached8 : NormedAddCommGroup (PositiveSmoothL2 C g) := inferInstance
private local instance cached9 : InnerProductSpace ℂ (PositiveSmoothL2 C g) := inferInstance
private local instance cached10 : NormedAddCommGroup (NegativeSmoothL2 C g) := inferInstance
private local instance cached11 : InnerProductSpace ℂ (NegativeSmoothL2 C g) := inferInstance

private local instance cached12 : NormedAddCommGroup (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached13 : InnerProductSpace ℂ (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached14 : NormedSpace ℂ (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached15 : NormedAddCommGroup (PositiveL2Space C g) := inferInstance
private local instance cached16 : InnerProductSpace ℂ (PositiveL2Space C g) := inferInstance
private local instance cached17 : NormedAddCommGroup (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached18 : InnerProductSpace ℂ (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached19 : NormedSpace ℂ (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance cached20 : NormedAddCommGroup (NegativeL2Space C g) := inferInstance
private local instance cached21 : InnerProductSpace ℂ (NegativeL2Space C g) := inferInstance

private local instance cached22 : CompleteSpace (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance cached23 : CompleteSpace (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb

private local instance cached24 : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
open IndexTheory.SpinCIndex.ProPublishedH1CoreConsumer
open IndexTheory.SpinCIndex.ProPeetreEnergyConsumer

open IndexTheory.SpinCIndex.ProPublishedH1HeatConsumer
open WeakDirac4

open IndexTheory.SpinCIndex.ProPublishedH1ResolventConsumer

open ProHermitianSobolevAliasesConsumer
open ProPublishedEnergySpacesConsumer

open ProPublishedSobolevResolventConsumer
open DifferentialGeometry.Integral.Measure

private local instance : MeasureTheory.IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

section Positive
local notation "inc" => positiveInclusion g ρ a b ha hb
local notation "D" => positiveDirac g q hm hq β ρ a b ha hb
local notation "hc" => positiveCoercive g q hm hq β ρ a b ha hb

/-- The original complete positive energy basis in the original L2 space. -/
def actualPositiveEigenbasis : HilbertBasis (EnergyEigenmode inc D hc) ℂ (PositiveL2Space C g) :=
  energyEigenbasis inc D hc
    (positiveInclusion_compact_dense (C := C) g ρ a b ha hb).1
    (positiveInclusion_compact_dense (C := C) g ρ a b ha hb).2

/-- The SAME shifted resolvent acts on this basis with reciprocal shifted rates. -/
theorem actualPositiveEigenbasis_resolvent (j : EnergyEigenmode inc D hc) :
    actualPositiveResolvent g q hm hq β ρ a b ha hb
      (actualPositiveEigenbasis g q hm hq β ρ a b ha hb j) =
      ((energyEigenrate inc D hc j + 1 : ℝ) : ℂ)⁻¹ •
        actualPositiveEigenbasis g q hm hq β ρ a b ha hb j := by
  have he : actualPositiveResolvent g q hm hq β ρ a b ha hb = energyResolvent inc D hc := rfl
  rw [he]
  exact (energyEigenbasis_apply inc D hc
    (positiveInclusion_compact_dense (C := C) g ρ a b ha hb).1
    (positiveInclusion_compact_dense (C := C) g ρ a b ha hb).2 j).trans
    (congrArg (fun z : ℂ => z • actualPositiveEigenbasis g q hm hq β ρ a b ha hb j)
      (energyEigenrate_inv_add_one inc D hc j).symm)

/-- Every original positive energy rate is nonnegative. -/
theorem actualPositiveEigenrate_nonneg (j : EnergyEigenmode inc D hc) :
    0 ≤ energyEigenrate inc D hc j :=
  energyEigenrate_nonneg inc D hc
    (positiveInclusion_compact_dense (C := C) g ρ a b ha hb).2 j

#check @actualPositiveEigenbasis
#print axioms actualPositiveEigenbasis
#print actualPositiveEigenbasis
#check @actualPositiveEigenbasis_resolvent
#print axioms actualPositiveEigenbasis_resolvent
#check @actualPositiveEigenrate_nonneg
#print axioms actualPositiveEigenrate_nonneg
end Positive

section Negative
local notation "inc" => negativeInclusion g ρ a b ha hb
local notation "D" => negativeDirac g q hm hq β ρ a b ha hb
local notation "hc" => negativeCoercive g q hm hq β ρ a b ha hb

/-- The original complete negative energy basis in the original L2 space. -/
def actualNegativeEigenbasis : HilbertBasis (EnergyEigenmode inc D hc) ℂ (NegativeL2Space C g) :=
  energyEigenbasis inc D hc
    (negativeInclusion_compact_dense (C := C) g ρ a b ha hb).1
    (negativeInclusion_compact_dense (C := C) g ρ a b ha hb).2

/-- The SAME shifted resolvent acts on this basis with reciprocal shifted rates. -/
theorem actualNegativeEigenbasis_resolvent (j : EnergyEigenmode inc D hc) :
    actualNegativeResolvent g q hm hq β ρ a b ha hb
      (actualNegativeEigenbasis g q hm hq β ρ a b ha hb j) =
      ((energyEigenrate inc D hc j + 1 : ℝ) : ℂ)⁻¹ •
        actualNegativeEigenbasis g q hm hq β ρ a b ha hb j := by
  have he : actualNegativeResolvent g q hm hq β ρ a b ha hb = energyResolvent inc D hc := rfl
  rw [he]
  exact (energyEigenbasis_apply inc D hc
    (negativeInclusion_compact_dense (C := C) g ρ a b ha hb).1
    (negativeInclusion_compact_dense (C := C) g ρ a b ha hb).2 j).trans
    (congrArg (fun z : ℂ => z • actualNegativeEigenbasis g q hm hq β ρ a b ha hb j)
      (energyEigenrate_inv_add_one inc D hc j).symm)

/-- Every original negative energy rate is nonnegative. -/
theorem actualNegativeEigenrate_nonneg (j : EnergyEigenmode inc D hc) :
    0 ≤ energyEigenrate inc D hc j :=
  energyEigenrate_nonneg inc D hc
    (negativeInclusion_compact_dense (C := C) g ρ a b ha hb).2 j

#check @actualNegativeEigenbasis
#print axioms actualNegativeEigenbasis
#print actualNegativeEigenbasis
#check @actualNegativeEigenbasis_resolvent
#print axioms actualNegativeEigenbasis_resolvent
#check @actualNegativeEigenrate_nonneg
#print axioms actualNegativeEigenrate_nonneg
end Negative

end Geometry

end IndexTheory.SpinCIndex.ProPublishedEnergySpectrumConsumer
