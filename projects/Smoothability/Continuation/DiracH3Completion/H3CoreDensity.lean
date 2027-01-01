import Continuation.DiracH3Completion.ThirdCoordinate
import Continuation.DiracH2Completion.H2Density

/-! Literal original H3 over H2: all ordered third coordinates, graph closure,
unchanged norm, completeness and dense original smooth image. No elliptic gain is asserted.
Fixed IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252. -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionH3
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal IndexTheory.Index.ComplexSmoothSections

private def rangeClosure {S X : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup X] [nX : NormedSpace ℂ X] (f : S →ₗ[ℂ] X) : Submodule ℂ X :=
  f.range.topologicalClosure

private theorem mem_rangeClosure {S X : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup X] [nX : NormedSpace ℂ X] (f : S →ₗ[ℂ] X) (s : S) :
    f s ∈ rangeClosure f := f.range.le_topologicalClosure ⟨s, rfl⟩

private theorem rangeClosure_complete {S X : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup X] [nX : NormedSpace ℂ X] [cX : CompleteSpace X]
    (f : S →ₗ[ℂ] X) : CompleteSpace (rangeClosure f) := by
  unfold rangeClosure
  infer_instance

private theorem rangeClosure_sequence {S X : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup X] [nX : NormedSpace ℂ X] (f : S →ₗ[ℂ] X)
    (x : rangeClosure f) : ∃ s : ℕ → S, Tendsto (fun n => f (s n)) atTop (𝓝 x.val) := by
  obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp x.property
  have he : ∀ n, ∃ s, f s = w n := hw
  choose s hs using he
  refine ⟨s, ?_⟩
  simpa only [hs] using ht

private theorem prod_pi_norm_sq {X Y K : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [Fintype K] (x : WithLp 2 (X × PiLp 2 (fun _ : K => Y))) :
    ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ∑ k, ‖x.snd k‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section FiniteCharts
variable [T2Space M] [UnitaryAtlas F V] [SecondCountableTopology F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  Spin4.volumeFinite g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  Spin4.volumeOpenPositive g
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

/-- All ordered third partials, with no symmetry quotient and genuine L2 norms. -/
abbrev ThirdJetAmbient := PiLp 2
  (fun _ : J × (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))) =>
    Lp F 2 (volume : Measure EuStd))

/-- The first factor is literally the previously constructed H2. -/
abbrev GraphAmbient := WithLp 2
  (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb ×
    ThirdJetAmbient (E := E) (F := F) (J := J))

private local instance graphNormedSpace :
    NormedSpace ℂ (GraphAmbient (F := F) (V := V) I g ρ a b ha hb) :=
  @WithLp.instProdNormedSpace 2 ℂ
    (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb)
    (ThirdJetAmbient (E := E) (F := F) (J := J)) _ _ _ _
    (lowerNormedSpace I g ρ a b ha hb) _

/-- Original smooth sections with their old H2 image and actual third partials. -/
def graphMap : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    GraphAmbient I g ρ a b ha hb :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    ((HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb).prod
      ((WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.pi fun j =>
        thirdDerivativeL2Linear I (a j.1) (b j.1) (ρ j.1).contMDiff
          (ha j.1) (hb j.1) (EuclideanSpace.single j.2.1 1)
          (EuclideanSpace.single j.2.2.1 1) (EuclideanSpace.single j.2.2.2 1))))

def h3Submodule : Submodule ℂ (GraphAmbient (F := F) (V := V) I g ρ a b ha hb) :=
  rangeClosure (nX := graphNormedSpace I g ρ a b ha hb) (graphMap I g ρ a b ha hb)

/-- The minimal third-order graph completion OVER the existing H2. -/
abbrev H3 := h3Submodule I g ρ a b ha hb

def smoothEmbeddingH3 : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ]
    H3 I g ρ a b ha hb :=
  (graphMap I g ρ a b ha hb).codRestrict _
    (mem_rangeClosure (nX := graphNormedSpace I g ρ a b ha hb) (graphMap I g ρ a b ha hb))

omit [SecondCountableTopology F] in
theorem smoothEmbeddingH3_norm_sq
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH3 I g ρ a b ha hb s‖ ^ 2 =
      ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ ^ 2 +
        ∑ j, ‖(graphMap I g ρ a b ha hb s).snd j‖ ^ 2 := by
  change ‖graphMap I g ρ a b ha hb s‖ ^ 2 = _
  exact prod_pi_norm_sq (graphMap I g ρ a b ha hb s)

instance h3Complete [CompleteSpace F] : CompleteSpace (H3 (F := F) (V := V) I g ρ a b ha hb) := by
  let _ : CompleteSpace (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb) :=
    HermitianSectionH2.h2Complete I g ρ a b ha hb
  exact rangeClosure_complete (nX := graphNormedSpace I g ρ a b ha hb)
    (graphMap I g ρ a b ha hb)

omit [SecondCountableTopology F] in
theorem exists_smooth_sequence (x : H3 (F := F) (V := V) I g ρ a b ha hb) :
    ∃ s : ℕ → SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      Tendsto (fun n => graphMap I g ρ a b ha hb (s n)) atTop (𝓝 x.val) :=
  rangeClosure_sequence (nX := graphNormedSpace I g ρ a b ha hb) (graphMap I g ρ a b ha hb) x

omit [SecondCountableTopology F] in
theorem denseRange_smoothEmbeddingH3 :
    DenseRange (smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb) :=
  Smoothability.DiracH2Completion.denseRange_of_subtype_sequence
    (smoothEmbeddingH3 I g ρ a b ha hb) (exists_smooth_sequence I g ρ a b ha hb)

end FiniteCharts
end IndexTheory.Index.HermitianSectionH3
