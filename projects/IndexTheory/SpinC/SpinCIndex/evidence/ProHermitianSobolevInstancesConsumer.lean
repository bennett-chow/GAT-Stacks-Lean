import IndexTheory.Index.HermitianSectionH4

/-! Explicit inherited normed-space structures for the original Hermitian
Sobolev completions. These use the existing subspace norms and complex module
operations. The named constructions avoid repeated broad instance searches;
they do not change the carriers, norms, inclusions or smooth lifts. -/

noncomputable section
open Bundle MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open IndexTheory.Index HermitianSectionL2
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex.ProHermitianSobolevInstancesConsumer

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
  [SecondCountableTopology F]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

/-- The inherited original normed additive group on H1. -/
@[instance_reducible] def groupH1 :
    NormedAddCommGroup (HermitianSectionH1.H1 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
attribute [local instance] groupH1
/-- The inherited original complex normed-space structure on H1. -/
@[instance_reducible] def normedH1 :
    NormedSpace ℂ (HermitianSectionH1.H1 (F := F) (V := V) I g ρ a b ha hb) :=
  Submodule.normedSpace (HermitianSectionH1.h1Submodule I g ρ a b ha hb)
attribute [local instance] normedH1

/-- The original product norm on the H2 graph ambient space. -/
@[instance_reducible] def ambientGroupH2 :
    NormedAddCommGroup (HermitianSectionH2.GraphAmbient (F := F) (V := V) I g ρ a b ha hb) :=
  WithLp.instProdNormedAddCommGroup 2 _ _
attribute [local instance] ambientGroupH2

/-- The inherited original normed additive group on H2. -/
@[instance_reducible] def groupH2 :
    NormedAddCommGroup (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
attribute [local instance] groupH2
private local instance normedAmbientH2 :
    NormedSpace ℂ (HermitianSectionH2.GraphAmbient (F := F) (V := V) I g ρ a b ha hb) :=
  WithLp.instProdNormedSpace 2 ℂ _ _
/-- The inherited original complex normed-space structure on H2. -/
@[instance_reducible] def normedH2 :
    NormedSpace ℂ (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb) :=
  Submodule.normedSpace (HermitianSectionH2.h2Submodule I g ρ a b ha hb)
attribute [local instance] normedH2

/-- The original product norm on the H3 graph ambient space. -/
@[instance_reducible] def ambientGroupH3 :
    NormedAddCommGroup (HermitianSectionH3.GraphAmbient (F := F) (V := V) I g ρ a b ha hb) :=
  WithLp.instProdNormedAddCommGroup 2 _ _
attribute [local instance] ambientGroupH3

/-- The inherited original normed additive group on H3. -/
@[instance_reducible] def groupH3 :
    NormedAddCommGroup (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
attribute [local instance] groupH3
private local instance normedAmbientH3 :
    NormedSpace ℂ (HermitianSectionH3.GraphAmbient (F := F) (V := V) I g ρ a b ha hb) :=
  WithLp.instProdNormedSpace 2 ℂ _ _
/-- The inherited original complex normed-space structure on H3. -/
@[instance_reducible] def normedH3 :
    NormedSpace ℂ (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :=
  Submodule.normedSpace (HermitianSectionH3.h3Submodule I g ρ a b ha hb)
attribute [local instance] normedH3

/-- The original product norm on the H4 graph ambient space. -/
@[instance_reducible] def ambientGroupH4 :
    NormedAddCommGroup (HermitianSectionH4.GraphAmbient (F := F) (V := V) I g ρ a b ha hb) :=
  WithLp.instProdNormedAddCommGroup 2 _ _
attribute [local instance] ambientGroupH4

/-- The inherited original normed additive group on H4. -/
@[instance_reducible] def groupH4 :
    NormedAddCommGroup (HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
attribute [local instance] groupH4
private local instance normedAmbientH4 :
    NormedSpace ℂ (HermitianSectionH4.GraphAmbient (F := F) (V := V) I g ρ a b ha hb) :=
  WithLp.instProdNormedSpace 2 ℂ _ _
/-- The inherited original complex normed-space structure on H4. -/
@[instance_reducible] def normedH4 :
    NormedSpace ℂ (HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb) :=
  Submodule.normedSpace (HermitianSectionH4.h4Submodule I g ρ a b ha hb)
attribute [local instance] normedH4



#check @groupH1
#print axioms groupH1
#print groupH1
#check @normedH1
#print axioms normedH1
#print normedH1
#check @ambientGroupH2
#print axioms ambientGroupH2
#print ambientGroupH2
#check @groupH2
#print axioms groupH2
#print groupH2
#check @normedH2
#print axioms normedH2
#print normedH2
#check @ambientGroupH3
#print axioms ambientGroupH3
#print ambientGroupH3
#check @groupH3
#print axioms groupH3
#print groupH3
#check @normedH3
#print axioms normedH3
#print normedH3
#check @ambientGroupH4
#print axioms ambientGroupH4
#print ambientGroupH4
#check @groupH4
#print axioms groupH4
#print groupH4
#check @normedH4
#print axioms normedH4
#print normedH4

end IndexTheory.SpinCIndex.ProHermitianSobolevInstancesConsumer
