/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Integrability
import DifferentialGeometry.Analysis.Integration.Measure.Differentiation.Rademacher
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.SmoothMapLipschitz
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Rademacher's theorem for actual Riemannian volume without compactness

Model-Haar almost-everywhere predicates pass through a chart's density and inverse.
The inverse is used only on its actual target, where it is a measurable embedding.
Compact chart neighborhoods identify the local measure with Riemannian volume;
second countability then assembles locally null exceptional sets. This construction
requires no measurability assumption on the predicate itself.

The resulting differentiability theorem applies to chartwise locally Lipschitz
functions and, in particular, to intrinsic Lipschitz functions. It retains an actual
almost-everywhere differentiability witness, independently of Lean's convention
for the gradient of a function at a point where it is not differentiable.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): private `ae_map_chartInverse_iff` from private
`integrable_map_extChartAt_symm_iff` in `Analysis/Integration/Measure/Chart/Integrability.lean`.
Changes: an almost-everywhere property in place of integrability.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Analysis.Integration.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem ae_map_chartInverse_iff
    (α : M) (μ : MeasureTheory.Measure E)
    (hμ : ∀ᵐ y ∂μ, y ∈ (extChartAt I α).target) {P : M → Prop} :
    (∀ᵐ x ∂MeasureTheory.Measure.map (extChartAt I α).symm μ, P x) ↔
      ∀ᵐ y ∂μ, P ((extChartAt I α).symm y) := by
  let T : Set E := (extChartAt I α).target
  have hT : MeasurableSet T := measurableSet_extChartAt_target (I := I) α
  let p : PartialHomeomorph M E :=
    { toPartialEquiv := extChartAt I α
      continuousOn_toFun := continuousOn_extChartAt α
      continuousOn_invFun := continuousOn_extChartAt_symm α }
  let s : T → M := fun y => (extChartAt I α).symm y
  have hs : MeasurableEmbedding s := by
    apply p.symm.isEmbedding_restrict.measurableEmbedding
    have hrange : Set.range s = (extChartAt I α).source := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (extChartAt I α).map_target y.property
      · intro hx
        exact ⟨⟨extChartAt I α x, (extChartAt I α).map_source hx⟩,
          (extChartAt I α).left_inv hx⟩
    change MeasurableSet (Set.range s)
    rw [hrange, extChartAt_source]
    exact (chartAt H α).open_source.measurableSet
  let η : MeasureTheory.Measure T := MeasureTheory.Measure.comap Subtype.val μ
  have hmap : MeasureTheory.Measure.map (Subtype.val : T → E) η = μ := by
    rw [map_comap_subtype_coe hT]
    exact MeasureTheory.Measure.restrict_eq_self_of_ae_mem hμ
  have hsymm : AEMeasurable (extChartAt I α).symm μ := by
    have ht : AEMeasurable (extChartAt I α).symm (μ.restrict T) :=
      (continuousOn_extChartAt_symm α).aemeasurable hT
    rwa [MeasureTheory.Measure.restrict_eq_self_of_ae_mem hμ] at ht
  have hsymmMap : AEMeasurable (extChartAt I α).symm
      (MeasureTheory.Measure.map (Subtype.val : T → E) η) := by
    simpa only [hmap] using hsymm
  have hsmap : MeasureTheory.Measure.map s η =
      MeasureTheory.Measure.map (extChartAt I α).symm μ := by
    calc
      _ = (MeasureTheory.Measure.map (Subtype.val : T → E) η).map
          (extChartAt I α).symm :=
        (AEMeasurable.map_map_of_aemeasurable hsymmMap
          measurable_subtype_coe.aemeasurable).symm
      _ = _ := by rw [hmap]
  calc
    (∀ᵐ x ∂MeasureTheory.Measure.map (extChartAt I α).symm μ, P x) ↔
        ∀ᵐ y : T ∂η, P (s y) := by
      rw [← hsmap]
      exact hs.ae_map_iff
    _ ↔ ∀ᵐ y ∂μ, P ((extChartAt I α).symm y) := by
      rw [← hmap]
      exact ((MeasurableEmbedding.subtype_coe hT).ae_map_iff
        (p := fun y => P ((extChartAt I α).symm y)) (μ := η)).symm

/-- Transfer an arbitrary almost-everywhere predicate from model Haar measure to a chart measure. -/
theorem ae_chartLocalMeasure_of_model_ae
    (g : SmoothRiemannianMetric I M) (α : M) {P : M → Prop}
    (hP : ∀ᵐ y ∂(modelHaar (E := E)), y ∈ (extChartAt I α).target →
      P ((extChartAt I α).symm y)) :
    ∀ᵐ x ∂chartLocalMeasure g α, P x := by
  let μ := (modelHaar (E := E)).restrict (extChartAt I α).target
  let d : E → ℝ≥0∞ := fun y => ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y))
  have hT := measurableSet_extChartAt_target (I := I) α
  have hp : ∀ᵐ y ∂μ, P ((extChartAt I α).symm y) := (ae_restrict_iff' hT).mpr hP
  have hd : ∀ᵐ y ∂μ.withDensity d, P ((extChartAt I α).symm y) :=
    (withDensity_absolutelyContinuous μ d).ae_le hp
  have ht : ∀ᵐ y ∂μ.withDensity d, y ∈ (extChartAt I α).target :=
    (withDensity_absolutelyContinuous μ d).ae_le (ae_restrict_mem hT)
  exact (ae_map_chartInverse_iff α (μ.withDensity d) ht).mpr hd

/-- Chartwise model-Haar null exceptional sets are null for actual Riemannian volume.

Only sigma-compactness is assumed; the manifold need not be compact or complete. -/
theorem ae_riemannianVolume_of_chart_model_ae [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {P : M → Prop}
    (hP : ∀ α : M, ∀ᵐ y ∂(modelHaar (E := E)), y ∈ (extChartAt I α).target →
      P ((extChartAt I α).symm y)) :
    ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g, P x := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let N : Set M := {x | ¬P x}
  have hN : riemannianVolumeMeasure (I := I) (M := M) g N = 0 := by
    apply measure_null_of_locally_null N
    intro x _
    obtain ⟨K, hK, hxK, hKs⟩ := exists_compact_subset (chartAt H x).open_source
      (mem_chart_source H x)
    have hp : ∀ᵐ y ∂(riemannianVolumeMeasure (I := I) (M := M) g).restrict K, P y := by
      rw [riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g x hK hKs]
      exact ae_mono MeasureTheory.Measure.restrict_le_self
        (ae_chartLocalMeasure_of_model_ae g x (hP x))
    have hnull : riemannianVolumeMeasure (I := I) (M := M) g (N ∩ K) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [(ae_restrict_iff' hK.measurableSet).mp hp] with y hy
      intro hyn
      exact hyn.1 (hy hyn.2)
    exact ⟨N ∩ K, inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hxK)), hnull⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with x hx
  exact not_not.mp hx

/-- A chartwise locally Lipschitz scalar function is differentiable almost everywhere for
actual Riemannian volume on a sigma-compact manifold. -/
theorem ae_mdifferentiableAt_of_chart_locallyLipschitz [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (f ∘ (extChartAt I α).symm)) :
    ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      MDifferentiableAt I 𝓘(ℝ, ℝ) f x := by
  apply ae_riemannianVolume_of_chart_model_ae g
  intro α
  filter_upwards [local_diff_ae (hf α)] with y hy
  intro hyt
  have hx := (extChartAt I α).map_target hyt
  rw [mdifferentiableAt_iff_source_of_mem_source (by simpa only [extChartAt_source] using hx),
    mdifferentiableWithinAt_iff_differentiableWithinAt]
  have hd := (hy hyt).congr_nhds (nhdsWithin_extChartAt_target_eq_of_mem hyt)
  simpa only [(extChartAt I α).right_inv hyt] using hd

open DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- An intrinsic Lipschitz bound for actual Riemannian extended distance implies local
Lipschitz regularity in every chart. No connectedness or completeness is required. -/
theorem locallyLipschitzOn_chart_of_distance_bound [T2Space M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (α : M) :
    LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : IsManifold I 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  have hf' : LipschitzWith L f := hf
  intro y hy
  obtain ⟨K, V, hV, hK⟩ := locallyLipschitzOn_extChartAt_symm (I := I) α hy
  refine ⟨L * K, V, hV, ?_⟩
  intro x hx z hz
  exact (hf' _ _).trans (by
    simpa only [ENNReal.coe_mul, mul_assoc] using mul_le_mul_right (hK hx hz) (L : ℝ≥0∞))

/-- An intrinsic Lipschitz scalar function is differentiable almost everywhere for
actual Riemannian volume, without a compactness or completeness assumption. -/
theorem ae_mdifferentiableAt_of_distance_bound [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      MDifferentiableAt I 𝓘(ℝ, ℝ) f x :=
  ae_mdifferentiableAt_of_chart_locallyLipschitz g
    (locallyLipschitzOn_chart_of_distance_bound g hf)

end RicciFlow.Analysis.Integration.Measure


