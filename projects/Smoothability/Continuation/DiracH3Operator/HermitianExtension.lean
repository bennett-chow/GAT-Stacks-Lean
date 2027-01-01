import Continuation.DiracH2Operator.AbstractExtension
import Continuation.DiracH3Completion.H3Projections

/-! Dense linear extension on the original Hermitian H3 graph before native
specialization. All local instances use its original inherited norm and module. -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionH3
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal IndexTheory.Index.ComplexSmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]

section FiniteCharts
variable [T2Space M] [UnitaryAtlas F V] [SecondCountableTopology F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) := Spin4.volumeFinite g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := Spin4.volumeOpenPositive g
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

private local instance lowerNormedAddCommGroup :
    NormedAddCommGroup (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb) := inferInstance
private local instance lowerNormedSpace :
    NormedSpace ℂ (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb) := by
  unfold HermitianSectionH2.H2 HermitianSectionH2.h2Submodule
  infer_instance
private local instance graphNormedSpace :
    NormedSpace ℂ (GraphAmbient (F := F) (V := V) I g ρ a b ha hb) :=
  @WithLp.instProdNormedSpace 2 ℂ
    (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb)
    (ThirdJetAmbient (E := E) (F := F) (J := J)) _ _ _ _
    (lowerNormedSpace I g ρ a b ha hb) _
/-- Normed-space structure with exactly the inherited H3 module and graph norm. -/
@[instance_reducible] def originalNormedSpace :
    NormedSpace ℂ (H3 (F := F) (V := V) I g ρ a b ha hb) where
  norm_smul_le c x := (graphNormedSpace I g ρ a b ha hb).norm_smul_le c x.val

private local instance h3BoundedSMul :
    IsBoundedSMul ℂ (H3 (F := F) (V := V) I g ρ a b ha hb) := by
  apply IsBoundedSMul.of_norm_smul_le
  intro c x
  exact (graphNormedSpace I g ρ a b ha hb).norm_smul_le c x.val

omit [SecondCountableTopology F] in
/-- The original H3 dense smooth embedding extends a bounded linear output
uniquely, preserving a given continuous square and the same pointwise bound. -/
theorem exists_unique_operator_extension_with_square
    {Y Z : Type*} [NormedAddCommGroup Y] [Module ℂ Y] [IsBoundedSMul ℂ Y]
    [CompleteSpace Y] [NormedAddCommGroup Z] [Module ℂ Z]
    (f : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ] Y)
    (p : Y →L[ℂ] Z) (q : H3 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] Z)
    (hcomm : ∀ ψ, p (f ψ) = q (smoothEmbeddingH3 I g ρ a b ha hb ψ))
    {K : ℝ} (hbound : ∀ ψ, ‖f ψ‖ ≤ K * ‖smoothEmbeddingH3 I g ρ a b ha hb ψ‖) :
    ∃! D : H3 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] Y,
      (∀ ψ, D (smoothEmbeddingH3 I g ρ a b ha hb ψ) = f ψ) ∧
      (∀ u, p (D u) = q u) ∧ (∀ u, ‖D u‖ ≤ K * ‖u‖) :=
  Smoothability.DiracH2Operator.exists_unique_extension_with_square_pointwise
    f (smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb)
    (denseRange_smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb) p q hcomm hbound

omit [SecondCountableTopology F] in
/-- Two continuous linear maps on original H3 agree if they agree on the
original dense smooth embedding. No common bound is needed for uniqueness. -/
theorem operator_ext_of_smooth {Y : Type*} [NormedAddCommGroup Y] [Module ℂ Y]
    (D Q : H3 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] Y)
    (h : ∀ ψ, D (smoothEmbeddingH3 I g ρ a b ha hb ψ) =
      Q (smoothEmbeddingH3 I g ρ a b ha hb ψ)) : D = Q := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_smoothEmbeddingH3 (F := F) (V := V)
    I g ρ a b ha hb) (isClosed_eq D.continuous Q.continuous)
  exact h

omit [SecondCountableTopology F] in
/-- Agreement with one smooth output identifies continuous maps on original H3. -/
theorem operator_eq_of_smooth_output {Y : Type*} [NormedAddCommGroup Y] [Module ℂ Y]
    (D Q : H3 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] Y)
    (f : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) → Y)
    (hD : ∀ ψ, D (smoothEmbeddingH3 I g ρ a b ha hb ψ) = f ψ)
    (hQ : ∀ ψ, Q (smoothEmbeddingH3 I g ρ a b ha hb ψ) = f ψ) : D = Q :=
  operator_ext_of_smooth (F := F) (V := V) I g ρ a b ha hb D Q
    (fun ψ => (hD ψ).trans (hQ ψ).symm)

omit [SecondCountableTopology F] in
/-- The smooth output bound extends by density and continuity in the original norm. -/
theorem operator_bound_of_smooth_output {Y : Type*} [NormedAddCommGroup Y] [Module ℂ Y]
    (D : H3 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] Y)
    (f : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) → Y)
    (hD : ∀ ψ, D (smoothEmbeddingH3 I g ρ a b ha hb ψ) = f ψ)
    {K : ℝ} (hbound : ∀ ψ, ‖f ψ‖ ≤ K * ‖smoothEmbeddingH3 I g ρ a b ha hb ψ‖) :
    ∀ u, ‖D u‖ ≤ K * ‖u‖ := by
  intro u
  apply isClosed_property (denseRange_smoothEmbeddingH3 (F := F) (V := V)
    I g ρ a b ha hb)
    (isClosed_le (continuous_norm.comp D.continuous) (continuous_const.mul continuous_norm))
  intro ψ
  exact (congrArg norm (hD ψ)).trans_le (hbound ψ)

end FiniteCharts
end IndexTheory.Index.HermitianSectionH3
