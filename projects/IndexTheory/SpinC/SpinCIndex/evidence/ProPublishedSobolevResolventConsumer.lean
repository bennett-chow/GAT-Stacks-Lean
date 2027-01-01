import SpinCIndex.evidence.ProPublishedH1HeatConsumer
import SpinCIndex.evidence.ProPublishedEnergySpacesConsumer
import SpinCIndex.evidence.ProEnergyResolventPairingConsumer
import SpinCIndex.evidence.ProPublishedH1ResolventConsumer
import SpinCIndex.evidence.ProFiniteSobolevRangeConsumer
import SpinCIndex.evidence.ProHermitianH4CompleteConsumer
import IndexTheory.Index.SpinorPerturbedH4Domain4

/-! The square of each original energy resolvent lifts boundedly into the
published faithful H4 space. The closed graph theorem supplies boundedness after three qualitative
finite regularity gains. The original gains belong to
Pro; this disjoint Air module composes them with the actual resolvent pair.
The same geometric connection, original H1/L2 objects and coercivity witness
are used throughout. Smooth spectral representatives are a separate issue. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedSobolevResolventConsumer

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
open ProHermitianH4CompleteConsumer
open ProPublishedEnergySpacesConsumer

private local instance aliasPositiveGrouph2 : NormedAddCommGroup
    (SpaceH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)) :=
  ProHermitianSobolevAliasesConsumer.groupH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)

private local instance aliasPositiveNormedh2 : NormedSpace ℂ
    (SpaceH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)) :=
  ProHermitianSobolevAliasesConsumer.normedH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)

private local instance aliasNegativeGrouph2 : NormedAddCommGroup
    (SpaceH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)) :=
  ProHermitianSobolevAliasesConsumer.groupH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)

private local instance aliasNegativeNormedh2 : NormedSpace ℂ
    (SpaceH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)) :=
  ProHermitianSobolevAliasesConsumer.normedH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)

private local instance aliasPositiveGrouph3 : NormedAddCommGroup
    (SpaceH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)) :=
  ProHermitianSobolevAliasesConsumer.groupH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)

private local instance aliasPositiveNormedh3 : NormedSpace ℂ
    (SpaceH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)) :=
  ProHermitianSobolevAliasesConsumer.normedH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)

private local instance aliasNegativeGrouph3 : NormedAddCommGroup
    (SpaceH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)) :=
  ProHermitianSobolevAliasesConsumer.groupH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)

private local instance aliasNegativeNormedh3 : NormedSpace ℂ
    (SpaceH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)) :=
  ProHermitianSobolevAliasesConsumer.normedH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)

private local instance aliasPositiveGrouph4 : NormedAddCommGroup
    (SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)) :=
  ProHermitianSobolevAliasesConsumer.groupH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)

private local instance aliasPositiveNormedh4 : NormedSpace ℂ
    (SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)) :=
  ProHermitianSobolevAliasesConsumer.normedH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)

private local instance aliasNegativeGrouph4 : NormedAddCommGroup
    (SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)) :=
  ProHermitianSobolevAliasesConsumer.groupH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)

private local instance aliasNegativeNormedh4 : NormedSpace ℂ
    (SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)) :=
  ProHermitianSobolevAliasesConsumer.normedH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)

private local instance aliasPositiveModuleH2 : Module ℂ
    (SpaceH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)) :=
  (ProHermitianSobolevAliasesConsumer.normedH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)).toModule

private local instance aliasNegativeModuleH2 : Module ℂ
    (SpaceH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)) :=
  (ProHermitianSobolevAliasesConsumer.normedH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)).toModule

private local instance aliasPositiveModuleH3 : Module ℂ
    (SpaceH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)) :=
  (ProHermitianSobolevAliasesConsumer.normedH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)).toModule

private local instance aliasNegativeModuleH3 : Module ℂ
    (SpaceH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)) :=
  (ProHermitianSobolevAliasesConsumer.normedH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)).toModule

private local instance aliasPositiveModuleH4 : Module ℂ
    (SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)) :=
  (ProHermitianSobolevAliasesConsumer.normedH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)).toModule

private local instance aliasNegativeModuleH4 : Module ℂ
    (SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)) :=
  (ProHermitianSobolevAliasesConsumer.normedH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)).toModule

/-- The original positive H2-to-L2 map with its concrete spinor structures. -/
def actualPositiveInclusionH2 :
    SpaceH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb) →L[ℂ]
      PositiveL2Space C g :=
  inclusionH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)

/-- The original negative H2-to-L2 map with its concrete spinor structures. -/
def actualNegativeInclusionH2 :
    SpaceH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb) →L[ℂ]
      NegativeL2Space C g :=
  inclusionH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)

/-- The original positive H3-to-L2 map with its concrete spinor structures. -/
def actualPositiveInclusionH3 :
    SpaceH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb) →L[ℂ]
      PositiveL2Space C g :=
  inclusionH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)

/-- The original negative H3-to-L2 map with its concrete spinor structures. -/
def actualNegativeInclusionH3 :
    SpaceH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb) →L[ℂ]
      NegativeL2Space C g :=
  inclusionH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)

/-- The original positive H4-to-L2 map with its concrete spinor structures. -/
def actualPositiveInclusionH4 :
    SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb) →L[ℂ]
      PositiveL2Space C g :=
  inclusionH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb)

/-- The original negative H4-to-L2 map with its concrete spinor structures. -/
def actualNegativeInclusionH4 :
    SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb) →L[ℂ]
      NegativeL2Space C g :=
  inclusionH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb)

/-- The original positive H1 variational solution, with the same coercivity
witness as the already constructed heat semigroup. -/
def actualPositiveSolution : PositiveL2Space C g →L[ℂ]
    H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb :=
  energySolution (𝕜 := ℂ)
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
    (actualH1_coercive g q hm hq β ρ a b ha hb).1

/-- The original shifted positive Dirac-square resolvent on L2. -/
def actualPositiveResolvent : PositiveL2Space C g →L[ℂ] PositiveL2Space C g :=
  energyResolvent (𝕜 := ℂ)
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
    (actualH1_coercive g q hm hq β ρ a b ha hb).1

/-- The original negative H1 variational solution, with the same coercivity
witness as the already constructed heat semigroup. -/
def actualNegativeSolution : NegativeL2Space C g →L[ℂ]
    H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb :=
  energySolution (𝕜 := ℂ)
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
    (actualH1_coercive g q hm hq β ρ a b ha hb).2

/-- The original shifted negative Dirac-square resolvent on L2. -/
def actualNegativeResolvent : NegativeL2Space C g →L[ℂ] NegativeL2Space C g :=
  energyResolvent (𝕜 := ℂ)
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
    (actualH1_coercive g q hm hq β ρ a b ha hb).2

private theorem actualPositiveSolution_dirac_pair (f : PositiveL2Space C g) :
    ∃ v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      inclusion I g ρ a b ha hb v = positiveH1Dirac C
        (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
        (actualPositiveSolution g q hm hq β ρ a b ha hb f) ∧
      negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb v =
        f - inclusion I g ρ a b ha hb (actualPositiveSolution g q hm hq β ρ a b ha hb f) := by
  simpa only [actualPositiveSolution] using
    actualPositiveResolvent_dirac_pair g q hm hq β ρ a b ha hb f

private theorem actualNegativeSolution_dirac_pair (f : NegativeL2Space C g) :
    ∃ v : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      inclusion I g ρ a b ha hb v = negativeH1Dirac C
        (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
        (actualNegativeSolution g q hm hq β ρ a b ha hb f) ∧
      positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb v =
        f - inclusion I g ρ a b ha hb (actualNegativeSolution g q hm hq β ρ a b ha hb f) := by
  simpa only [actualNegativeSolution] using
    actualNegativeResolvent_dirac_pair g q hm hq β ρ a b ha hb f

/-- A unique bounded complex-linear lift of the square of the actual
positive resolvent through the unchanged faithful H4-to-L2 inclusion. -/
theorem exists_actualPositiveResolventSquared_H4 :
    ∃! Q : PositiveL2Space C g →L[ℂ]
        SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb),
      (actualPositiveInclusionH4 g ρ a b ha hb).comp Q =
      (actualPositiveResolvent g q hm hq β ρ a b ha hb).comp
        (actualPositiveResolvent g q hm hq β ρ a b ha hb) := by
  let : CompleteSpace (SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha (positiveBundleSupport ρ b hb)) :=
    ProHermitianH4CompleteConsumer.completeH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha (positiveBundleSupport ρ b hb)
  have g2 := PerturbedH2Peetre4.exists_perturbed_H2_Peetre_lifts
    (C := C) g q hm hq β ρ a b ha hb
  refine Exists.elim g2 (fun K₂ hgain => ?_)
  have h₂p := hgain.2.1
  have h₂n := hgain.2.2
  have g3 := PerturbedH3Domain4.exists_perturbed_H3_Peetre_lifts
    (C := C) g q hm hq β ρ a b ha hb
  refine Exists.elim g3 (fun K₃ hgain => ?_)
  have h₃p := hgain.2.1
  have h₃n := hgain.2.2
  have g4 := PerturbedH4Domain4.exists_perturbed_H4_Peetre_lifts
    (C := C) g q hm hq β ρ a b ha hb
  refine Exists.elim g4 (fun K₄ hgain => ?_)
  have h₄ := hgain.2.1
  have h := ProFiniteSobolevRangeConsumer.exists_unique_squared_resolvent_lift_of_range_gains
    (W₄ := SpaceH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha (positiveBundleSupport ρ b hb))
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
    (negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
    (actualPositiveSolution g q hm hq β ρ a b ha hb)
    (actualPositiveInclusionH2 g ρ a b ha hb)
    (actualNegativeInclusionH3 g ρ a b ha hb)
    (actualPositiveInclusionH4 g ρ a b ha hb)
  have h := h
    (inclusionH4_injective (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha (positiveBundleSupport ρ b hb))
  have h := h
    (fun u v => (u,v) ∈ plusTransposeGraph
      (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β))
    (fun u v => (u,v) ∈ minusTransposeGraph
      (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β))
  have h := h
    (fun u => (PerturbedH1Domain4.mem_perturbed_positive_graph_iff_H1
      g q hm hq β ρ a b ha hb _ _).mpr ⟨u, rfl, rfl⟩)
  have h := h
    (fun v => (PerturbedH1Domain4.mem_perturbed_negative_graph_iff_H1
      g q hm hq β ρ a b ha hb _ _).mpr ⟨v, rfl, rfl⟩)
  have h := h
    (actualPositiveSolution_dirac_pair g q hm hq β ρ a b ha hb)
  have h := h
    (fun u v hv => (h₂p u v hv).exists.imp
      (fun _ hw => hw.1))
  have h := h
    (fun u v hv => (h₃n u v hv).exists.imp
      (fun _ hw => hw.1))
  have h := h
    (fun u v hv => (h₄ u v hv).exists.imp (fun _ hw => hw.1))
  exact h

/-- A unique bounded complex-linear lift of the square of the actual
negative resolvent through the unchanged faithful H4-to-L2 inclusion. -/
theorem exists_actualNegativeResolventSquared_H4 :
    ∃! Q : NegativeL2Space C g →L[ℂ]
        SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb),
      (actualNegativeInclusionH4 g ρ a b ha hb).comp Q =
      (actualNegativeResolvent g q hm hq β ρ a b ha hb).comp
        (actualNegativeResolvent g q hm hq β ρ a b ha hb) := by
  let : CompleteSpace (SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha (negativeBundleSupport ρ b hb)) :=
    ProHermitianH4CompleteConsumer.completeH4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha (negativeBundleSupport ρ b hb)
  have g2 := PerturbedH2Peetre4.exists_perturbed_H2_Peetre_lifts
    (C := C) g q hm hq β ρ a b ha hb
  refine Exists.elim g2 (fun K₂ hgain => ?_)
  have h₂p := hgain.2.1
  have h₂n := hgain.2.2
  have g3 := PerturbedH3Domain4.exists_perturbed_H3_Peetre_lifts
    (C := C) g q hm hq β ρ a b ha hb
  refine Exists.elim g3 (fun K₃ hgain => ?_)
  have h₃p := hgain.2.1
  have h₃n := hgain.2.2
  have g4 := PerturbedH4Domain4.exists_perturbed_H4_Peetre_lifts
    (C := C) g q hm hq β ρ a b ha hb
  refine Exists.elim g4 (fun K₄ hgain => ?_)
  have h₄ := hgain.2.2
  have h := ProFiniteSobolevRangeConsumer.exists_unique_squared_resolvent_lift_of_range_gains
    (W₄ := SpaceH4 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha (negativeBundleSupport ρ b hb))
    (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
    (positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb)
    (actualNegativeSolution g q hm hq β ρ a b ha hb)
    (actualNegativeInclusionH2 g ρ a b ha hb)
    (actualPositiveInclusionH3 g ρ a b ha hb)
    (actualNegativeInclusionH4 g ρ a b ha hb)
  have h := h
    (inclusionH4_injective (F := negativeSpinors)
      (V := C.negativeCore.Fiber) I g ρ a b ha (negativeBundleSupport ρ b hb))
  have h := h
    (fun u v => (u,v) ∈ minusTransposeGraph
      (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β))
    (fun u v => (u,v) ∈ plusTransposeGraph
      (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β))
  have h := h
    (fun u => (PerturbedH1Domain4.mem_perturbed_negative_graph_iff_H1
      g q hm hq β ρ a b ha hb _ _).mpr ⟨u, rfl, rfl⟩)
  have h := h
    (fun v => (PerturbedH1Domain4.mem_perturbed_positive_graph_iff_H1
      g q hm hq β ρ a b ha hb _ _).mpr ⟨v, rfl, rfl⟩)
  have h := h
    (actualNegativeSolution_dirac_pair g q hm hq β ρ a b ha hb)
  have h := h
    (fun u v hv => (h₂n u v hv).exists.imp
      (fun _ hw => hw.1))
  have h := h
    (fun u v hv => (h₃p u v hv).exists.imp
      (fun _ hw => hw.1))
  have h := h
    (fun u v hv => (h₄ u v hv).exists.imp (fun _ hw => hw.1))
  exact h

#check @actualPositiveSolution
#print axioms actualPositiveSolution
#check @actualPositiveResolvent
#print axioms actualPositiveResolvent
#check @exists_actualPositiveResolventSquared_H4
#print axioms exists_actualPositiveResolventSquared_H4
#print actualPositiveSolution
#print actualPositiveResolvent
#check @actualNegativeSolution
#print axioms actualNegativeSolution
#check @actualNegativeResolvent
#print axioms actualNegativeResolvent
#check @exists_actualNegativeResolventSquared_H4
#print axioms exists_actualNegativeResolventSquared_H4
#print actualNegativeSolution
#print actualNegativeResolvent

#check @actualPositiveInclusionH2
#print axioms actualPositiveInclusionH2
#print actualPositiveInclusionH2
#check @actualNegativeInclusionH2
#print axioms actualNegativeInclusionH2
#print actualNegativeInclusionH2
#check @actualPositiveInclusionH3
#print axioms actualPositiveInclusionH3
#print actualPositiveInclusionH3
#check @actualNegativeInclusionH3
#print axioms actualNegativeInclusionH3
#print actualNegativeInclusionH3
#check @actualPositiveInclusionH4
#print axioms actualPositiveInclusionH4
#print actualPositiveInclusionH4
#check @actualNegativeInclusionH4
#print axioms actualNegativeInclusionH4
#print actualNegativeInclusionH4

end Geometry

end IndexTheory.SpinCIndex.ProPublishedSobolevResolventConsumer
