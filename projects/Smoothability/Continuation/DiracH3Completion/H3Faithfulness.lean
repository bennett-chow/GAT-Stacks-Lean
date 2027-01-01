import Continuation.DiracH3Completion.H3Projections
import Continuation.DiracH2Faithfulness.H2Faithfulness

/-! Faithfulness of the literal H3-to-H2 and H3-to-H1 projections from
the existing genuine Euclidean partial-derivative closability theorem.
Fixed IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252. -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionH3
open Bundle MeasureTheory Filter Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal IndexTheory.Index.ComplexSmoothSections

private theorem tendsto_of_limit_eq {X : Type*} [TopologicalSpace X]
    {f : ℕ → X} {x y : X} (h : Tendsto f atTop (𝓝 x)) (he : x = y) :
    Tendsto f atTop (𝓝 y) := he ▸ h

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

omit [SecondCountableTopology F] in
/-- Faithfulness follows from zero-limit closability of the actual first derivative
of each second-coordinate derivative, whose L2 limit is controlled by the OLD H2. -/
theorem toH2_eq_zero [FiniteDimensional ℝ F]
    (x : H3 (F := F) (V := V) I g ρ a b ha hb)
    (hx : toH2 I g ρ a b ha hb x = 0) : x = 0 := by
  have hseq := exists_smooth_sequence (F := F) (V := V) I g ρ a b ha hb x
  obtain ⟨s,hs⟩ := hseq
  have hfirst : Tendsto (fun n => HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb (s n))
      atTop (𝓝 0) := by
    have ht := ((WithLp.fstL 2 ℂ
      (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb)
      (ThirdJetAmbient (E := E) (F := F) (J := J))).continuous.tendsto x.val).comp hs
    change Tendsto _ atTop (𝓝 (toH2 I g ρ a b ha hb x)) at ht
    exact tendsto_of_limit_eq ht hx
  have hvalues (j : J) (i k : Fin (Module.finrank ℝ E)) : Tendsto
      (fun n => HermitianSectionH2.secondDerivativeL2Linear I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
        (toSection I _ (s n))) atTop (𝓝 0) := by
    have ht := ((HermitianSectionH2.secondJetCoordinate
      I g ρ a b ha hb j i k).continuous.tendsto 0).comp hfirst
    exact tendsto_of_limit_eq ht
      (ContinuousLinearMap.map_zero (HermitianSectionH2.secondJetCoordinate I g ρ a b ha hb j i k))
  have hcoords (j : J ×
      (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)))) :
      Tendsto (fun n => (graphMap I g ρ a b ha hb (s n)).snd j)
        atTop (𝓝 (x.val.snd j)) :=
    (((PiLp.proj 2 (fun _ : J ×
      (Fin (Module.finrank ℝ E) × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))) =>
      Lp F 2 (volume : Measure EuStd)) j).comp
        (WithLp.sndL 2 ℂ _ _)).continuous.tendsto x.val).comp hs
  have hthird0 (j : J) (i k l : Fin (Module.finrank ℝ E)) : x.val.snd (j,i,k,l) = 0 := by
    apply HermitianSectionH1.partial_derivative_closable_toLp_volume l
      (u := fun n => HermitianSectionH2.secondDerivativeCoordinatesLinear I (a j) (b j)
        (ρ j).contMDiff (ha j) (hb j) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
        (toSection I _ (s n)))
      (fun n => (secondDerivativeCoordinates_contDiff I (a j) (b j)
        (ρ j).contMDiff (ha j) (hb j) (toSection I _ (s n))
        (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)).of_le (by simp))
      (fun n => HermitianSectionH2.secondDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))
      (fun n => thirdDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
        (EuclideanSpace.single l 1))
    · exact hvalues j i k
    · exact hcoords (j,i,k,l)
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact hx
  · apply (WithLp.equiv 2 _).injective
    funext j
    exact hthird0 j.1 j.2.1 j.2.2.1 j.2.2.2

omit [SecondCountableTopology F] in
theorem toH2_injective [FiniteDimensional ℝ F] :
    Function.Injective (toH2 (F := F) (V := V) I g ρ a b ha hb) := by
  intro x y h
  have hm := (toH2 (F := F) (V := V) I g ρ a b ha hb).map_sub x y
  have hz := hm.trans (sub_eq_zero.mpr h)
  exact sub_eq_zero.mp (toH2_eq_zero (F := F) (V := V) I g ρ a b ha hb (x-y) hz)

omit [SecondCountableTopology F] in
theorem toH1_injective [FiniteDimensional ℝ F] :
    Function.Injective (toH1 (F := F) (V := V) I g ρ a b ha hb) :=
  (HermitianSectionH2.toH1_injective (F := F) (V := V) I g ρ a b ha hb).comp
    (toH2_injective (F := F) (V := V) I g ρ a b ha hb)

end FiniteCharts
end IndexTheory.Index.HermitianSectionH3
