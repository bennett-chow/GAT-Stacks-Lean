import IndexTheory.Index.HermitianSectionH2Rellich
import IndexTheory.Index.VectorWeakDerivative
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualOriginalH1WeakCharts4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionH1 HermitianSectionL2 HermitianSectionChartL2
open scoped Manifold ContDiff Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] [UnitaryAtlas F V] [SecondCountableTopology F] [CompleteSpace F]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

/-- Every actual defining value coordinate of the original H1 graph equals
the cutoff chart image of its genuine original global L2 representative. -/
theorem definingChartValue_eq_chartL2
    (u : H1 (F := F) (V := V) I g ρ a b ha hb) (j : J) :
    u.val.snd (j,none) =
      chartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (inclusion I g ρ a b ha hb u) := by
  obtain ⟨s,hs⟩ := exists_smooth_sequence I g ρ a b ha hb u
  have ht : Tendsto (fun n => smoothEmbeddingH1 I g ρ a b ha hb (s n)) atTop (𝓝 u) :=
    tendsto_subtype_rng.mpr hs
  have hcoord : Tendsto (fun n => (graphMap I g ρ a b ha hb (s n)).snd (j,none))
      atTop (𝓝 (u.val.snd (j,none))) :=
    (((PiLp.proj 2 (fun _ : J × Option (Fin (Module.finrank ℝ E)) =>
      Lp F 2 (volume : Measure EuStd)) (j,none)).comp
      (WithLp.sndL 2 ℂ _ _)).continuous.tendsto u.val).comp hs
  have hglobal := ((chartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)).continuous.tendsto _).comp
    (((inclusion I g ρ a b ha hb).continuous.tendsto u).comp ht)
  have he (n : ℕ) : (graphMap I g ρ a b ha hb (s n)).snd (j,none) =
      smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (s n) := rfl
  apply tendsto_nhds_unique hcoord
  simpa only [Function.comp_def,inclusion_smoothEmbedding,chartL2_smoothEmbedding,he] using hglobal

/-- The actual defining first jets are genuine weak partial derivatives of
the original L2 representative's cutoff coordinates. The pinned predicate
is derivative-first, and every real continuous linear test is retained. -/
theorem definingChartDerivative_hasWeakPartialDeriv
    (u : H1 (F := F) (V := V) I g ρ a b ha hb) (j : J)
    (i : Fin (Module.finrank ℝ E)) :
    ∀ L : F →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun y => L (u.val.snd (j,some i) y))
      (fun y => L (chartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (inclusion I g ρ a b ha hb u) y)) Set.univ := by
  obtain ⟨s,hs⟩ := exists_smooth_sequence I g ρ a b ha hb u
  have hcoords (k : J × Option (Fin (Module.finrank ℝ E))) : Tendsto
      (fun n => (graphMap I g ρ a b ha hb (s n)).snd k) atTop (𝓝 (u.val.snd k)) :=
    (((PiLp.proj 2 (fun _ : J × Option (Fin (Module.finrank ℝ E)) =>
      Lp F 2 (volume : Measure EuStd)) k).comp
      (WithLp.sndL 2 ℂ _ _)).continuous.tendsto u.val).comp hs
  rw [← definingChartValue_eq_chartL2 I g ρ a b ha hb u j]
  apply VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume i
    (fun n => (chartCoordinates_contDiff I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I (riemannianVolumeMeasure I M g) (s n))).of_le (by simp))
    (fun n => chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I (riemannianVolumeMeasure I M g) (s n)))
    (fun n => chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I (riemannianVolumeMeasure I M g) (s n)) (EuclideanSpace.single i 1))
  · exact hcoords (j,none)
  · exact hcoords (j,some i)
end IndexTheory.Index.ActualOriginalH1WeakCharts4
#print axioms IndexTheory.Index.ActualOriginalH1WeakCharts4.definingChartDerivative_hasWeakPartialDeriv
#lint- only unusedArguments simpNF synTaut
