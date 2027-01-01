import IndexTheory.Index.HermitianLocalClassicalChart
import IndexTheory.Index.HermitianFiniteZeroCover
import IndexTheory.Index.HermitianChartZeroConverse
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.HermitianNonzeroH4Chart
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2
open scoped Manifold ContDiff Topology ENNReal BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [UnitaryAtlas F V]
  [SecondCountableTopology F] [CompleteSpace F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

open HermitianChartZeroConverse HermitianFiniteZeroCover
private local instance finiteComplex : FiniteDimensional ℂ F :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ F

include ha hb in
omit [ContMDiffVectorBundle ∞ F V I] [I.Boundaryless] in
/-- A nonzero literal original H4 section has a genuinely nonempty open
uncut chart region with pointwise nonzero continuous representative. The
representative is AE that of the original L2 inclusion, not an extra premise. -/
private theorem nonzero_from_local
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)) (hu : u ≠ 0)
    (hlocal : ∀ j : J, IsOpen {y : EuStd | pushed I (a j) (ρ j) y ≠ 0} ∧
      ∃ w : EuStd → F, ContDiffOn ℝ 1 w {y : EuStd | pushed I (a j) (ρ j) y ≠ 0} ∧
      (∀ᵐ y ∂(volume : Measure EuStd), pushed I (a j) (ρ j) y ≠ 0 →
        w y = pushed I (a j)
          (HermitianSectionLocalL2.localL2 (F := F) (V := V)
            I (riemannianVolumeMeasure I M g) (b j) u) y)) :
    ∃ j : J, ∃ Ω : Set EuStd, ∃ w : EuStd → F,
      IsOpen Ω ∧ Ω.Nonempty ∧ Ω ⊆ chartTargetEuclid (I := I) (a j) ∧
      inverseChartImage I (a j) Ω ⊆ (trivializationAt F V (b j)).baseSet ∧
      ContinuousOn w Ω ∧ (∀ y ∈ Ω, w y ≠ 0) ∧
      (∀ᵐ y ∂(volume : Measure EuStd), y ∈ Ω →
        w y = HermitianSectionLocalL2.localL2 (F := F) (V := V)
          I (riemannianVolumeMeasure I M g) (b j)
          u
          ((extChartAt I (a j)).symm (toEuclidean.symm y))) := by
  classical
  let U (j : J) : Set EuStd := {y | pushed I (a j) (ρ j) y ≠ 0}
  choose w hw hwAE using fun j => (hlocal j).2
  have hU (j : J) : IsOpen (U j) := (hlocal j).1
  have htarget (j : J) : U j ⊆ chartTargetEuclid (I := I) (a j) := by
    intro y hy
    by_contra hn
    exact hy (pushed_apply_of_notMem I (a j) (ρ j) hn)
  have hbase (j : J) : inverseChartImage I (a j) (U j) ⊆ (trivializationAt F V (b j)).baseSet := by
    rintro _ ⟨y,hy,rfl⟩
    apply hb j
    apply subset_tsupport
    have hy' := hy
    change pushed I (a j) (ρ j) y ≠ 0 at hy'
    rw [pushed_apply_of_mem I (a j) (ρ j) (htarget j hy)] at hy'
    exact hy'
  have hAE (j : J) : ∀ᵐ y ∂(volume : Measure EuStd), y ∈ U j →
      w j y = HermitianSectionLocalL2.localL2 (F := F) (V := V)
        I (riemannianVolumeMeasure I M g) (b j)
        u
        ((extChartAt I (a j)).symm (toEuclidean.symm y)) := by
    filter_upwards [hwAE j] with y hy
    intro hyU
    exact (hy hyU).trans (pushed_apply_of_mem I (a j) _ (htarget j hyU))
  have hnonzero : ∃ j : J, ∃ y ∈ U j, w j y ≠ 0 := by
    by_contra hn
    push Not at hn
    have hz := eq_zero_of_local_zero_neighborhoods (F := F) (V := V)
      I (riemannianVolumeMeasure I M g)
      u (by
        intro p
        obtain ⟨j,hpj,hpy⟩ := HermitianLocalClassicalChart.defining_nonzero_cover I ρ a ha p
        have hps : p ∈ (extChartAt I (a j)).source := by
          simpa only [extChartAt_source_eq_chartAt_source] using ha j (subset_tsupport _ hpj)
        have hpU : p ∈ inverseChartImage I (a j) (U j) := by
          refine ⟨toEuclidean (extChartAt I (a j) p),hpy,?_⟩
          change (extChartAt I (a j)).symm (toEuclidean.symm (toEuclidean (extChartAt I (a j) p))) = p
          rw [ContinuousLinearEquiv.symm_apply_apply]
          exact (extChartAt I (a j)).left_inv hps
        exact ⟨b j,inverseChartImage I (a j) (U j),inverseChartImage_isOpen I (a j) (hU j) (htarget j),
          hpU,hbase j,localL2_ae_zero_of_chart_zero (F := F) (V := V) I g (a j) (b j) _
            (hU j) (htarget j) (w j) (hAE j) (fun y hy => hn j y hy)⟩)
    exact hu hz
  obtain ⟨j,y,hy,hwy⟩ := hnonzero
  let Ω : Set EuStd := U j ∩ (w j) ⁻¹' ({0} : Set F)ᶜ
  have hΩ : IsOpen Ω := (hw j).continuousOn.isOpen_inter_preimage (hU j) isClosed_singleton.isOpen_compl
  refine ⟨j,Ω,w j,hΩ,⟨y,hy,hwy⟩,inter_subset_left.trans (htarget j),?_,
    (hw j).continuousOn.mono inter_subset_left,(fun _ hy => hy.2),?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact hbase j ⟨z,hz.1,rfl⟩
  · filter_upwards [hAE j] with z hz
    exact fun h => hz h.1
private theorem map_ne_zero {A B : Type*} [Zero A] [Zero B]
    (f : A → B) (hf : Function.Injective f) (h0 : f 0 = 0)
    (u : A) (hu : u ≠ 0) : f u ≠ 0 :=
  fun h => hu (hf (h.trans h0.symm))

/-- Every nonzero literal original H4 section has a genuine nonempty open
uncut chart on which its actual continuous local representative is nonzero. -/
abbrev exists_nonzero_continuous_chart
    (hdim : Module.finrank ℝ E = 4)
    (u : HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb) (hu : u ≠ 0) :=
  nonzero_from_local (F := F) (V := V) I g ρ a b ha hb
    (HermitianSectionH4.inclusion (F := F) (V := V) I g ρ a b ha hb u)
    (map_ne_zero (HermitianSectionH4.inclusion (F := F) (V := V) I g ρ a b ha hb)
      (HermitianSectionH4.inclusion_injective (F := F) (V := V) I g ρ a b ha hb)
      ((HermitianSectionH4.inclusion (F := F) (V := V) I g ρ a b ha hb).map_zero) u hu)
    (fun j => HermitianLocalClassicalChart.exists_original_H4_local_C1
      (F := F) (V := V) I g ρ a b ha hb hdim j u)

end IndexTheory.Index.HermitianNonzeroH4Chart
