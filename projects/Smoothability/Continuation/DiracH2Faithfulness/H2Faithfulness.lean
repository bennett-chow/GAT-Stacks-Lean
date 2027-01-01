import Continuation.DiracH2Completion.All
import Continuation.DiracH2Faithfulness.Analysis.PartialClosability

/-! Faithfulness of the original H2-to-H1 projection from actual derivative closability. -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionH2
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

omit [SecondCountableTopology F] in
/-- Faithfulness follows from zero-limit closability of the actual first derivative
of each first-coordinate derivative, whose L2 limit is controlled by the OLD H1. -/
theorem toH1_eq_zero [FiniteDimensional ℝ F]
    (x : H2 (F := F) (V := V) I g ρ a b ha hb)
    (hx : toH1 I g ρ a b ha hb x = 0) : x = 0 := by
  obtain ⟨s, hs⟩ := exists_smooth_sequence I g ρ a b ha hb x
  have hfirst : Tendsto (fun n => HermitianSectionH1.smoothEmbeddingH1 I g ρ a b ha hb (s n))
      atTop (𝓝 0) := by
    have ht := ((WithLp.fstL 2 ℂ
      (HermitianSectionH1.H1 (F := F) (V := V) I g ρ a b ha hb)
      (SecondJetAmbient (E := E) (F := F) (J := J))).continuous.tendsto x.val).comp hs
    change Tendsto _ atTop (𝓝 (toH1 I g ρ a b ha hb x)) at ht
    rw [hx] at ht
    exact ht
  have hvalues (j : J) (i : Fin (Module.finrank ℝ E)) : Tendsto
      (fun n => HermitianSectionH1.derivativeL2Linear I (a j) (b j) (ρ j).contMDiff
        (ha j) (hb j) (EuclideanSpace.single i 1) (toSection I _ (s n))) atTop (𝓝 0) := by
    have ht := (((PiLp.proj 2
        (fun _ : J × Option (Fin (Module.finrank ℝ E)) => Lp F 2 (volume : Measure EuStd))
        (j, some i)).comp ((WithLp.sndL 2 ℂ _ _).comp
          (HermitianSectionH1.h1Submodule (F := F) (V := V)
            I g ρ a b ha hb).subtypeL)).continuous.tendsto 0).comp hfirst
    convert ht using 1
    · funext n
      rfl
    · simp only [map_zero]
  have hcoords (j : J × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))) : Tendsto
      (fun n => (graphMap I g ρ a b ha hb (s n)).snd j) atTop (𝓝 (x.val.snd j)) :=
    (((PiLp.proj 2 (fun _ : J × (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) =>
      Lp F 2 (volume : Measure EuStd)) j).comp
        (WithLp.sndL 2 ℂ _ _)).continuous.tendsto x.val).comp hs
  have hsecond0 (j : J) (i k : Fin (Module.finrank ℝ E)) : x.val.snd (j,i,k) = 0 := by
    apply HermitianSectionH1.partial_derivative_closable_toLp_volume k
      (u := fun n y => fderiv ℝ
        (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ (s n))) y
          (EuclideanSpace.single i 1))
      (fun n => (derivativeCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ (s n)) (EuclideanSpace.single i 1)).of_le (by simp))
      (fun n => chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ (s n)) (EuclideanSpace.single i 1))
      (fun n => secondDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ (s n)) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))
    · exact hvalues j i
    · exact hcoords (j,i,k)
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact hx
  · apply (WithLp.equiv 2 _).injective
    funext j
    exact hsecond0 j.1 j.2.1 j.2.2

omit [SecondCountableTopology F] in
theorem toH1_injective [FiniteDimensional ℝ F] :
    Function.Injective (toH1 (F := F) (V := V) I g ρ a b ha hb) :=
  (LinearMap.ker_eq_bot (f := (toH1 (F := F) (V := V) I g ρ a b ha hb).toLinearMap)).mp
    ((LinearMap.ker_eq_bot' (f := (toH1 (F := F) (V := V) I g ρ a b ha hb).toLinearMap)).mpr
      (toH1_eq_zero I g ρ a b ha hb))

end FiniteCharts
end IndexTheory.Index.HermitianSectionH2
