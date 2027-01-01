import SpinCIndex.evidence.ProPublishedH1HeatConsumer
import SpinCIndex.evidence.ProEnergyResolventPairingConsumer

/-! The energy resolvent satisfies the actual composed first-order Dirac
system. This is the first bridge needed to feed Pro's finite Sobolev gains;
no H⁴ gain or smooth spectral regularity is assumed or asserted. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedH1ResolventConsumer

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

private local instance : NormedAddCommGroup (PositiveSmoothL2 C g) := inferInstance
private local instance : InnerProductSpace ℂ (PositiveSmoothL2 C g) := inferInstance
private local instance : NormedAddCommGroup (NegativeSmoothL2 C g) := inferInstance
private local instance : InnerProductSpace ℂ (NegativeSmoothL2 C g) := inferInstance

private local instance : NormedAddCommGroup (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : InnerProductSpace ℂ (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : NormedSpace ℂ (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : NormedAddCommGroup (PositiveL2Space C g) := inferInstance
private local instance : InnerProductSpace ℂ (PositiveL2Space C g) := inferInstance
private local instance : NormedAddCommGroup (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : InnerProductSpace ℂ (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : NormedSpace ℂ (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) := inferInstance
private local instance : NormedAddCommGroup (NegativeL2Space C g) := inferInstance
private local instance : InnerProductSpace ℂ (NegativeL2Space C g) := inferInstance

private local instance : CompleteSpace (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
private local instance : CompleteSpace (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb

private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
open IndexTheory.SpinCIndex.ProPublishedH1CoreConsumer
open IndexTheory.SpinCIndex.ProPeetreEnergyConsumer

open IndexTheory.SpinCIndex.ProPublishedH1HeatConsumer
open WeakDirac4

/-- The actual positive energy resolvent has its first Dirac derivative
in the opposite original H¹ domain, solving the shifted original square. -/
theorem actualPositiveResolvent_dirac_pair (f : PositiveL2Space C g) :
    let u := energySolution (𝕜 := ℂ)
      (V := H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (H := PositiveL2Space C g) (F := NegativeL2Space C g)
      (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
      (positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
      (actualH1_coercive g q hm hq β ρ a b ha hb).1 f
    ∃ v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      inclusion I g ρ a b ha hb v = positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u ∧
      negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb v = f - inclusion I g ρ a b ha hb u := by
  let u := energySolution (𝕜 := ℂ)
    (V := H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (H := PositiveL2Space C g) (F := NegativeL2Space C g)
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
    (actualH1_coercive g q hm hq β ρ a b ha hb).1 f
  have hp := PerturbedH1Domain4.mem_perturbed_negative_graph_iff_H1
    (C := C) g q hm hq β ρ a b ha hb
    (positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u)
    (f - inclusion I g ρ a b ha hb u)
  apply hp.mp
  apply (mem_minusTransposeGraph _ g q hm _ _ _).mpr
  intro s
  have hs := ProEnergyResolventPairingConsumer.smoothEnergySolution_transpose_equation
    (V := H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (H := PositiveL2Space C g) (F := NegativeL2Space C g)
    (E := PositiveSmoothL2 C g) (E' := NegativeSmoothL2 C g)
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
    (actualH1_coercive g q hm hq β ρ a b ha hb).1
    (actualPositiveCore g q hm hq β ρ a b ha hb)
    (positiveSmoothEmbedding C g) (negativeSmoothEmbedding C g)
    (actualPositiveCore_embeddings g q hm hq β ρ a b ha hb).1
    (actualPositiveCore_embeddings g q hm hq β ρ a b ha hb).2 f s
  exact hs

#check @actualPositiveResolvent_dirac_pair
#print axioms actualPositiveResolvent_dirac_pair

/-- The actual negative energy resolvent has its first Dirac derivative
in the opposite original H¹ domain, solving the shifted original square. -/
theorem actualNegativeResolvent_dirac_pair (f : NegativeL2Space C g) :
    let u := energySolution (𝕜 := ℂ)
      (V := H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (H := NegativeL2Space C g) (F := PositiveL2Space C g)
      (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
      (negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
      (actualH1_coercive g q hm hq β ρ a b ha hb).2 f
    ∃ v : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      inclusion I g ρ a b ha hb v = negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u ∧
      positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb v = f - inclusion I g ρ a b ha hb u := by
  let u := energySolution (𝕜 := ℂ)
    (V := H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (H := NegativeL2Space C g) (F := PositiveL2Space C g)
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
    (actualH1_coercive g q hm hq β ρ a b ha hb).2 f
  have hp := PerturbedH1Domain4.mem_perturbed_positive_graph_iff_H1
    (C := C) g q hm hq β ρ a b ha hb
    (negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u)
    (f - inclusion I g ρ a b ha hb u)
  apply hp.mp
  apply (mem_plusTransposeGraph _ g q hm _ _ _).mpr
  intro s
  have hs := ProEnergyResolventPairingConsumer.smoothEnergySolution_transpose_equation
    (V := H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (H := NegativeL2Space C g) (F := PositiveL2Space C g)
    (E := NegativeSmoothL2 C g) (E' := PositiveSmoothL2 C g)
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
    (actualH1_coercive g q hm hq β ρ a b ha hb).2
    (actualNegativeCore g q hm hq β ρ a b ha hb)
    (negativeSmoothEmbedding C g) (positiveSmoothEmbedding C g)
    (actualNegativeCore_embeddings g q hm hq β ρ a b ha hb).1
    (actualNegativeCore_embeddings g q hm hq β ρ a b ha hb).2 f s
  exact hs

#check @actualNegativeResolvent_dirac_pair
#print axioms actualNegativeResolvent_dirac_pair

end IndexTheory.SpinCIndex.ProPublishedH1ResolventConsumer
