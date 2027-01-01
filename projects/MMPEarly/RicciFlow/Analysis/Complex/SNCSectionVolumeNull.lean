/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.FiniteSNCChartCover

/-! Native smooth Riemannian volume-nullity of an actual SNC section divisor. -/

noncomputable section
open Set Bundle MeasureTheory Filter
open scoped Bundle Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open DifferentialGeometry.ComplexDifferential.GlobalSNCSectionCapacity
open DifferentialGeometry.ComplexDifferential.FiniteSNCChartCover
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry.ComplexDifferential.SNCSectionVolumeNull

private theorem coordinate_haar_null {n : ℕ} (i : Fin (n + 2)) :
    modelHaar (E := Model (n + 2)) {x | coord n i x = 0} = 0 := by
  let : MeasurableSpace (Model (n + 2)) := borel _
  let : BorelSpace (Model (n + 2)) := ⟨rfl⟩
  let f : Model (n + 2) →ₗ[ℝ] ℂ := (coord n i).toLinearMap.restrictScalars ℝ
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro h
    have hv : (EuclideanSpace.single i 1 : Model (n + 2)) ∈ LinearMap.ker f := by
      rw [h]
      exact Submodule.mem_top
    change (EuclideanSpace.single i 1 : Model (n + 2)) i = 0 at hv
    simp at hv
  exact Measure.addHaar_submodule (modelHaar (E := Model (n + 2))) (LinearMap.ker f) hker

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (n + 2)) M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  {V : M → Type v} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))]


omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] in
private theorem image_null [SigmaCompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M)
    (q : PartialDiffeomorph 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2))
      (Model (n + 2)) M 1)
    {A : Set (Model (n + 2))} (hA : @MeasurableSet _ (borel (Model (n + 2))) A)
    (hsub : A ⊆ q.source) (hnull : modelHaar (E := Model (n + 2)) A = 0) :
    riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g (q '' A) = 0 := by
  rw [riemannianVolumeMeasure_image_param_eq g q hA hsub,
    Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]

omit [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, Module ℝ (V x)] [∀ x : M, IsScalarTower ℝ ℂ (V x)]
  [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))] in
/-- Every supplied local SNC divisor is null for the actual smooth Riemannian volume.
The original second countability supplies the countable globalization; no global compactness
or finite-volume hypothesis is used. -/
theorem volume_zero_of_localSNC (σ : HolSection (E := Model (n + 2)) (V := V))
    (hσ : ∀ x : M, Nonempty (LocalSNCChartAt σ x))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M) :
    letI : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
      (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
    letI : SigmaCompactSpace M := inferInstance
    riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g {x | σ x = 0} = 0 := by
  let : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  let : SigmaCompactSpace M := inferInstance
  classical
  let : MeasurableSpace (Model (n + 2)) := borel _
  let : BorelSpace (Model (n + 2)) := ⟨rfl⟩
  apply measure_null_of_locally_null
  intro x _hx
  obtain ⟨d, _hr, hR, hc⟩ := (hσ x).some.exists_normalized
  let q : PartialDiffeomorph 𝓘(ℝ, Model (n + 2)) 𝓘(ℝ, Model (n + 2))
      (Model (n + 2)) M 1 := {
    toPartialEquiv := (d.realChart ()).toPartialEquiv
    open_source := (d.realChart ()).open_source
    open_target := (d.realChart ()).open_target
    contMDiffOn_toFun := (d.realChart ()).contMDiffOn_toFun.of_le (by simp)
    contMDiffOn_invFun := (d.realChart ()).contMDiffOn_invFun.of_le (by simp) }
  let U := q '' Metric.ball (0 : Model (n + 2)) (1/4)
  let Z : Set (Model (n + 2)) := ⋃ i ∈ d.s (), {z | coord n i z = 0}
  let A := Metric.ball (0 : Model (n + 2)) (1/4) ∩ Z
  have hΩ {z : Model (n + 2)} (hz : z ∈ Metric.ball 0 (1/4)) : z ∈ d.Ω () := by
    apply d.closedBall_subset ()
    rw [hR]
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans (by norm_num))
  have hsource : Metric.ball (0 : Model (n + 2)) (1/4) ⊆ q.source :=
    fun z hz => d.source_subset () (hΩ hz)
  have hU : IsOpen U :=
    q.toOpenPartialHomeomorph.isOpen_image_of_subset_source Metric.isOpen_ball hsource
  have hxU : x ∈ U := ⟨0, by simp, hc⟩
  have hZmeas : MeasurableSet Z :=
    (d.s ()).measurableSet_biUnion fun i _ =>
      isClosed_singleton.preimage (coord n i).continuous |>.measurableSet
  have hZnull : modelHaar (E := Model (n + 2)) Z = 0 :=
    (measure_biUnion_null_iff (d.s ()).countable_toSet).mpr fun i _ => coordinate_haar_null i
  have hAnull := image_null g q (measurableSet_ball.inter hZmeas)
    (inter_subset_left.trans hsource) (measure_mono_null inter_subset_right hZnull)
  have heq : {y | σ y = 0} ∩ U = q '' A := by
    ext y
    constructor
    · rintro ⟨hy, z, hz, rfl⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      have hn : ¬ ∀ i ∈ d.s (), coord n i z ≠ 0 := by
        intro hi
        have hreg : z ∈ coordinateDomain d () :=
          (mem_regularSet_iff (d.Ω ()) (d.s ()) z).mpr ⟨hΩ hz, hi⟩
        exact ((d.chart_regular_iff () (hΩ hz)).mpr hreg) hy
      push Not at hn
      simpa only [Z, mem_iUnion, mem_ofPred_eq, exists_prop] using hn
    · rintro ⟨z, ⟨hz, hzi⟩, rfl⟩
      refine ⟨?_, ⟨z, hz, rfl⟩⟩
      by_contra hn
      have hall := ((mem_regularSet_iff (d.Ω ()) (d.s ()) z).mp
        ((d.chart_regular_iff () (hΩ hz)).mp hn)).2
      obtain ⟨i, hi, hiz⟩ := (show ∃ i ∈ d.s (), coord n i z = 0 from by
        simpa only [Z, mem_iUnion, mem_ofPred_eq, exists_prop] using hzi)
      exact hall i hi hiz
  refine ⟨{y | σ y = 0} ∩ U,
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)), ?_⟩
  rw [heq]
  exact hAnull

omit [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M]
  [∀ x : M, Module ℝ (V x)] [∀ x : M, IsScalarTower ℝ ℂ (V x)]
  [∀ x : M, IsTopologicalAddGroup (V x)]
  [∀ x : M, ContinuousConstSMul ℝ (V x)] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))] in
/-- An actual holomorphic section with local SNC normal forms is nonzero almost everywhere
for every smooth Riemannian metric on the original manifold. -/
theorem ae_ne_zero_of_localSNC (σ : HolSection (E := Model (n + 2)) (V := V))
    (hσ : ∀ x : M, Nonempty (LocalSNCChartAt σ x))
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model (n + 2)) M) :
    letI : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
      (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
    letI : SigmaCompactSpace M := inferInstance
    ∀ᵐ x ∂riemannianVolumeMeasure 𝓘(ℝ, Model (n + 2)) M g, σ x ≠ 0 := by
  let : LocallyCompactSpace M := locallyCompactSpace_of_chartedSpace
    (Model (n + 2)) (Model (n + 2)) 𝓘(ℝ, Model (n + 2)) M
  let : SigmaCompactSpace M := inferInstance
  exact measure_eq_zero_iff_ae_notMem.mp (volume_zero_of_localSNC σ hσ g)

end DifferentialGeometry.ComplexDifferential.SNCSectionVolumeNull
