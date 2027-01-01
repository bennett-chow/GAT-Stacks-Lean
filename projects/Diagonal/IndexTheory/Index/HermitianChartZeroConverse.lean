import IndexTheory.Index.HermitianSectionChartAE
import DifferentialGeometry.Analysis.Integration.Measure.Chart.NullSets
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.HermitianChartZeroConverse
open Bundle Filter Set MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionLocalL2
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The actual inverse-chart image of a Euclidean set. -/
def inverseChartImage (a : M) (Ω : Set EuStd) : Set M :=
  (fun y => (extChartAt I a).symm (toEuclidean.symm y)) '' Ω

/-- The inverse image is exactly the genuine source restricted to the forward coordinate preimage. -/
theorem inverseChartImage_eq (a : M) {Ω : Set EuStd}
    (hΩtarget : Ω ⊆ chartTargetEuclid (I := I) a) :
    inverseChartImage I a Ω = (chartAt H a).source ∩
      (fun x => toEuclidean (extChartAt I a x)) ⁻¹' Ω := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyt : toEuclidean.symm y ∈ (extChartAt I a).target := by
      simpa only [chartTargetEuclid_eq_preimage_symm, mem_preimage] using hΩtarget hy
    refine ⟨?_, ?_⟩
    · simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I a).map_target hyt
    · change toEuclidean (extChartAt I a ((extChartAt I a).symm (toEuclidean.symm y))) ∈ Ω
      simpa only [(extChartAt I a).right_inv hyt, ContinuousLinearEquiv.apply_symm_apply] using hy
  · intro hp
    refine ⟨toEuclidean (extChartAt I a p), hp.2, ?_⟩
    change (extChartAt I a).symm (toEuclidean.symm (toEuclidean (extChartAt I a p))) = p
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I a).left_inv (by simpa only [extChartAt_source_eq_chartAt_source] using hp.1)

theorem inverseChartImage_isOpen (a : M) {Ω : Set EuStd} (hΩ : IsOpen Ω)
    (hΩtarget : Ω ⊆ chartTargetEuclid (I := I) a) : IsOpen (inverseChartImage I a Ω) := by
  rw [inverseChartImage_eq I a hΩtarget]
  apply ContinuousOn.isOpen_inter_preimage _ (chartAt H a).open_source hΩ
  apply (toEuclidean (E := E)).continuous.comp_continuousOn
  simpa only [extChartAt_source_eq_chartAt_source] using continuousOn_extChartAt (I := I) a

theorem inverseChartImage_subset_source (a : M) {Ω : Set EuStd}
    (hΩtarget : Ω ⊆ chartTargetEuclid (I := I) a) :
    inverseChartImage I a Ω ⊆ (chartAt H a).source := by
  rw [inverseChartImage_eq I a hΩtarget]
  exact inter_subset_left

variable [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- Actual Euclidean AE predicates transport back to original Riemannian volume
on the true inverse image. The donor proves chart-density null transport;
no arbitrary null-set-preserving coordinate-change hypothesis is supplied. -/
theorem ae_inverseChartImage_of_ae_chart
    (g : SmoothRiemannianMetric I M) (a : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩtarget : Ω ⊆ chartTargetEuclid (I := I) a)
    {P : M → Prop}
    (hP : ∀ᵐ y ∂(volume : Measure EuStd), y ∈ Ω →
      P ((extChartAt I a).symm (toEuclidean.symm y))) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict (inverseChartImage I a Ω), P x := by
  let N : Set EuStd := {y | y ∈ Ω ∧ ¬ P ((extChartAt I a).symm (toEuclidean.symm y))}
  have hN : (volume : Measure EuStd) N = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hP] with y hy
    intro hbad
    exact hbad.2 (hy hbad.1)
  have hnull := chart_preimage_null (I := I) g a
    (measure_mono_null (inter_subset_left : N ∩ chartTargetEuclid (I := I) a ⊆ N) hN)
  have havoid := measure_eq_zero_iff_ae_notMem.mp hnull
  rw [ae_restrict_iff' (inverseChartImage_isOpen I a hΩ hΩtarget).measurableSet]
  filter_upwards [havoid] with x hx
  intro hxU
  have hxs := inverseChartImage_subset_source I a hΩtarget hxU
  have hcoord : toEuclidean (extChartAt I a x) ∈ Ω := by
    rw [inverseChartImage_eq I a hΩtarget] at hxU
    exact hxU.2
  by_contra hn
  apply hx
  refine ⟨hxs, hcoord, ?_⟩
  simpa only [ContinuousLinearEquiv.symm_apply_apply,
    (extChartAt I a).left_inv (by simpa only [extChartAt_source_eq_chartAt_source] using hxs)] using hn

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F] [CompleteSpace F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [UnitaryAtlas F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g

/-- Pointwise zero of the SAME actual chart representative yields original local-L2
AE zero on the actual inverse image. Continuity is not needed in this direction. -/
theorem localL2_ae_zero_of_chart_zero
    (g : SmoothRiemannianMetric I M) (a b : M)
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    {Ω : Set EuStd} (hΩ : IsOpen Ω)
    (hΩtarget : Ω ⊆ chartTargetEuclid (I := I) a)
    (w : EuStd → F)
    (hwAE : ∀ᵐ y ∂(volume : Measure EuStd), y ∈ Ω →
      w y = localL2 I (riemannianVolumeMeasure I M g) b u
        ((extChartAt I a).symm (toEuclidean.symm y)))
    (hwzero : EqOn w 0 Ω) :
    (localL2 I (riemannianVolumeMeasure I M g) b u : M → F)
      =ᵐ[(riemannianVolumeMeasure I M g).restrict (inverseChartImage I a Ω)] 0 := by
  apply ae_inverseChartImage_of_ae_chart I g a hΩ hΩtarget
  filter_upwards [hwAE] with y hy
  intro hyΩ
  exact (hy hyΩ).symm.trans (hwzero hyΩ)
end IndexTheory.Index.HermitianChartZeroConverse
