import SpinCIndex.evidence.ProHermitianSobolevInstancesConsumer

/-! Transparent names for the ORIGINAL Sobolev completions. The ordinary
`def` aliases let typeclass search use their inherited structures directly.
Every carrier, norm, inclusion and smooth lift below is definitionally the
published Pro object; no quotient, replacement completion or new norm occurs. -/

noncomputable section
open Bundle MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open IndexTheory.Index HermitianSectionL2
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex.ProHermitianSobolevAliasesConsumer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [CompactSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
  
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

/-- A transparent name for the original H2 completion. -/
def SpaceH2 : Type _ := HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb

/-- The unchanged inherited normed additive group on the named completion. -/
instance groupH2 : NormedAddCommGroup (SpaceH2 (F := F) (V := V) I g ρ a b ha hb) :=
  ProHermitianSobolevInstancesConsumer.groupH2 (F := F) (V := V) I g ρ a b ha hb

/-- The unchanged complex normed-space structure on the named completion. -/
instance normedH2 : NormedSpace ℂ (SpaceH2 (F := F) (V := V) I g ρ a b ha hb) :=
  ProHermitianSobolevInstancesConsumer.normedH2 (F := F) (V := V) I g ρ a b ha hb

/-- The original H2-to-L2 inclusion, with its original norm and action. -/
def inclusionH2 : SpaceH2 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) :=
  HermitianSectionH2.inclusion (F := F) (V := V) I g ρ a b ha hb

/-- The original smooth-to-H2 map into the same completion. -/
def smoothLiftH2 : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    SpaceH2 (F := F) (V := V) I g ρ a b ha hb :=
  HermitianSectionH2.smoothEmbeddingH2 (F := F) (V := V) I g ρ a b ha hb

/-- A transparent name for the original H3 completion. -/
def SpaceH3 : Type _ := HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb

/-- The unchanged inherited normed additive group on the named completion. -/
instance groupH3 : NormedAddCommGroup (SpaceH3 (F := F) (V := V) I g ρ a b ha hb) :=
  ProHermitianSobolevInstancesConsumer.groupH3 (F := F) (V := V) I g ρ a b ha hb

/-- The unchanged complex normed-space structure on the named completion. -/
instance normedH3 : NormedSpace ℂ (SpaceH3 (F := F) (V := V) I g ρ a b ha hb) :=
  ProHermitianSobolevInstancesConsumer.normedH3 (F := F) (V := V) I g ρ a b ha hb

/-- The original H3-to-L2 inclusion, with its original norm and action. -/
def inclusionH3 : SpaceH3 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) :=
  HermitianSectionH3.inclusion (F := F) (V := V) I g ρ a b ha hb

/-- The original smooth-to-H3 map into the same completion. -/
def smoothLiftH3 : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    SpaceH3 (F := F) (V := V) I g ρ a b ha hb :=
  HermitianSectionH3.smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb

/-- A transparent name for the original H4 completion. -/
def SpaceH4 : Type _ := HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb

/-- The unchanged inherited normed additive group on the named completion. -/
instance groupH4 : NormedAddCommGroup (SpaceH4 (F := F) (V := V) I g ρ a b ha hb) :=
  ProHermitianSobolevInstancesConsumer.groupH4 (F := F) (V := V) I g ρ a b ha hb

/-- The unchanged complex normed-space structure on the named completion. -/
instance normedH4 : NormedSpace ℂ (SpaceH4 (F := F) (V := V) I g ρ a b ha hb) :=
  ProHermitianSobolevInstancesConsumer.normedH4 (F := F) (V := V) I g ρ a b ha hb

/-- The original H4-to-L2 inclusion, with its original norm and action. -/
def inclusionH4 : SpaceH4 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) :=
  HermitianSectionH4.inclusion (F := F) (V := V) I g ρ a b ha hb

/-- The original smooth-to-H4 map into the same completion. -/
def smoothLiftH4 : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    SpaceH4 (F := F) (V := V) I g ρ a b ha hb :=
  HermitianSectionH4.smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb

/-- The original nonexpanding H4-to-H3 projection. -/
def projectionH4 : SpaceH4 (F := F) (V := V) I g ρ a b ha hb →L[ℂ]
    SpaceH3 (F := F) (V := V) I g ρ a b ha hb :=
  HermitianSectionH4.toH3 (F := F) (V := V) I g ρ a b ha hb

/-- Original smooth density, expressed using the transparent H3 name. -/
theorem denseRange_smoothLiftH3 :
    DenseRange (smoothLiftH3 (F := F) (V := V) I g ρ a b ha hb) :=
  HermitianSectionH3.denseRange_smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb

/-- Original smooth density, expressed using the transparent H4 name. -/
theorem denseRange_smoothLiftH4 :
    DenseRange (smoothLiftH4 (F := F) (V := V) I g ρ a b ha hb) :=
  HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := F) (V := V) I g ρ a b ha hb

/-- The named inclusion is the unchanged faithful H4 inclusion. -/
theorem inclusionH4_injective [FiniteDimensional ℝ F] :
    Function.Injective (inclusionH4 (F := F) (V := V) I g ρ a b ha hb) :=
  HermitianSectionH4.inclusion_injective (F := F) (V := V) I g ρ a b ha hb

/-- The named projection has the original nonexpansion bound. -/
theorem projectionH4_norm_le (w : SpaceH4 (F := F) (V := V) I g ρ a b ha hb) :
    ‖projectionH4 (F := F) (V := V) I g ρ a b ha hb w‖ ≤ ‖w‖ :=
  HermitianSectionH4.toH3_norm_le (F := F) (V := V) I g ρ a b ha hb w

/-- The original smooth H4 lift projects to the original smooth H3 lift. -/
theorem projectionH4_smooth (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    projectionH4 (F := F) (V := V) I g ρ a b ha hb
      (smoothLiftH4 (F := F) (V := V) I g ρ a b ha hb s) =
    smoothLiftH3 (F := F) (V := V) I g ρ a b ha hb s := rfl

/-- The original smooth H4 lift retains exactly its original L2 image. -/
theorem inclusionH4_smooth (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    inclusionH4 (F := F) (V := V) I g ρ a b ha hb
      (smoothLiftH4 (F := F) (V := V) I g ρ a b ha hb s) =
    smoothEmbedding I (riemannianVolumeMeasure I M g) s := rfl

#check @SpaceH2
#print axioms SpaceH2
#print SpaceH2
#check @groupH2
#print axioms groupH2
#print groupH2
#check @normedH2
#print axioms normedH2
#print normedH2
#check @inclusionH2
#print axioms inclusionH2
#print inclusionH2
#check @smoothLiftH2
#print axioms smoothLiftH2
#print smoothLiftH2
#check @SpaceH3
#print axioms SpaceH3
#print SpaceH3
#check @groupH3
#print axioms groupH3
#print groupH3
#check @normedH3
#print axioms normedH3
#print normedH3
#check @inclusionH3
#print axioms inclusionH3
#print inclusionH3
#check @smoothLiftH3
#print axioms smoothLiftH3
#print smoothLiftH3
#check @SpaceH4
#print axioms SpaceH4
#print SpaceH4
#check @groupH4
#print axioms groupH4
#print groupH4
#check @normedH4
#print axioms normedH4
#print normedH4
#check @inclusionH4
#print axioms inclusionH4
#print inclusionH4
#check @smoothLiftH4
#print axioms smoothLiftH4
#print smoothLiftH4
#check @projectionH4
#print axioms projectionH4
#print projectionH4

#check @denseRange_smoothLiftH3
#print axioms denseRange_smoothLiftH3

#check @denseRange_smoothLiftH4
#print axioms denseRange_smoothLiftH4

#check @inclusionH4_injective
#print axioms inclusionH4_injective

#check @projectionH4_norm_le
#print axioms projectionH4_norm_le

#check @projectionH4_smooth
#print axioms projectionH4_smooth

#check @inclusionH4_smooth
#print axioms inclusionH4_smooth

end IndexTheory.SpinCIndex.ProHermitianSobolevAliasesConsumer
