/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRowmove

/-! # Intrinsic restoration along the actual local isometry -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

open scoped BoundedContinuousFunction

/-- Principal witnesses through each retained point, locally in any preferred chart. -/
def nativeDiscPrincipalRange (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] (S : Set V) : Prop :=
  ∀ p : V, let c := chartAt F p
    ∀ z ∈ c.target, ∃ D ∈ 𝓝 z, ∀ x ∈ D, c.symm x ∈ S → ∃ f : F → ℂ, f x ≠ 0 ∧
      ∀ w ∈ D, DifferentiableAt ℂ f w ∧ (f w ≠ 0 → c.symm w ∈ S)

/-- Only the tensor comparison on the source and the principal shape
of the image are required. The intrinsic comparison is a conclusion. -/
def nativeDiscMarkingRestoreContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Type*} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℝ, F) ∞ U]
    [T2Space U] [SigmaCompactSpace U] [Nonempty U] [PreconnectedSpace U]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [PreconnectedSpace V]
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) U) (h : SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (i : U → V),
    IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i → Function.Injective i →
    nativeDiscPrincipalRange F (range i) →
    (∀ (x : U) (v w : TangentSpace 𝓘(ℝ, F) x),
      g.inner x v w = h.inner (i x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x v)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x w)) →
    let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace U := g.toPseudoMetricSpace
    let : PseudoMetricSpace V := h.toPseudoMetricSpace
    letI : MeasurableSpace U := borel U
    letI : BorelSpace U := ⟨rfl⟩
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    Isometry i ∧ DenseRange i ∧ MeasurableEmbedding i ∧
      MeasurePreserving i (riemannianVolumeMeasure 𝓘(ℝ, F) U g)
        (riemannianVolumeMeasure 𝓘(ℝ, F) V h) ∧
      ∃! e : UniformSpace.Completion U ≃ᵢ UniformSpace.Completion V,
        ∀ x : U, e x = (i x : UniformSpace.Completion V)

open private cover_null from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenFull
open private disc_dense_completion from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenLength
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric
open _root_.Metric

private lemma principal_full {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℂ, F) ∞ V] [T2Space V] [SigmaCompactSpace V]
    (W : TopologicalSpace.Opens V) (hd : Dense (W : Set V))
    (hp : nativeDiscPrincipalRange F (W : Set V)) (h : SmoothRiemannianMetric 𝓘(ℝ, F) V) :
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    ∀ᵐ x ∂riemannianVolumeMeasure 𝓘(ℝ, F) V h, x ∈ W := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  change riemannianVolumeMeasure 𝓘(ℝ, F) V h (W : Set V)ᶜ = 0
  apply Geometry.Measure.riemannianVolumeMeasure_eq_zero_of_chart_preimages h
    W.isOpen.measurableSet.compl
  intro a
  let c := chartAt F a
  have ht : (extChartAt 𝓘(ℝ, F) a).target = c.target := by
    rw [extChartAt_target]
    change id ⁻¹' c.target ∩ range id = c.target
    simp
  rw [ht, extChartAt_coe_symm]
  let B := c.target \ (c.target ∩ c.symm ⁻¹' (W : Set V))
  have hm : MeasurableSet B := c.open_target.measurableSet.diff
    (c.isOpen_inter_preimage_symm W.isOpen).measurableSet
  refine measure_mono_null ?_ (cover_null modelHaar c.target B hm sdiff_subset ?_)
  · rintro z ⟨hz, h⟩
    exact ⟨h, fun h' => hz h'.2⟩
  intro z hz
  obtain ⟨D, hD, hf⟩ := hp a z hz
  obtain ⟨r, hr, hs⟩ := _root_.Metric.mem_nhds_iff.mp (inter_mem hD (c.open_target.mem_nhds hz))
  have ho := c.symm.isOpen_image_of_subset_source isOpen_ball
    (show ball z r ⊆ c.target from fun w hw => (hs hw).2)
  obtain ⟨_, hx, x, hxr, rfl⟩ := ((mem_closure_iff_frequently.mp (hd (c.symm z))).and_eventually
    (ho.mem_nhds ⟨z, mem_ball_self hr, rfl⟩)).exists
  obtain ⟨f, hn, he⟩ := hf x (hs hxr).1 hx
  refine ⟨r, x, f, hr, hxr, hn, fun y hy => ⟨(he y (hs hy).1).1, ?_⟩⟩
  intro hy'
  by_contra hny
  exact hy'.2 ⟨hy'.1, (he y (hs hy).1).2 hny⟩

private lemma principal_dense {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [PreconnectedSpace V]
    {S : Set V} (hne : S.Nonempty) (hp : nativeDiscPrincipalRange F S) :
    Dense S := by
  refine (native_disc_open_connected (F := F) S hne ?_).1
  intro p
  let c := chartAt F p
  have hs : p ∈ c.source := mem_chart_source _ _
  have ht := c.map_source hs
  obtain ⟨D, hD, hf⟩ := hp p (c p) ht
  obtain ⟨U, hu, ho, hm⟩ := _root_.mem_nhds_iff.mp (inter_mem hD (c.open_target.mem_nhds ht))
  refine ⟨c, U, hs, ho, fun _ h => (hu h).2, hm, ?_⟩
  intro z hz hz'
  obtain ⟨f, hn, he⟩ := hf z (hu hz).1 hz'
  exact ⟨f, hn, fun w hw => he w (hu hw).1⟩

private lemma principal_distance {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {U : Type*} [TopologicalSpace U] [ChartedSpace F U]
    [IsManifold 𝓘(ℝ, F) ∞ U] [T2Space U] {V : Type*} [TopologicalSpace V]
    [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V] [T2Space V] [SigmaCompactSpace V]
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) U) (h : SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (i : U → V) (hi : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ i)
    (hj : Function.Injective i) (hd : Dense (range i))
    (hp : nativeDiscPrincipalRange F (range i))
    (hg : ∀ (x : U) (v w : TangentSpace 𝓘(ℝ, F) x),
      g.inner x v w = h.inner (i x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x v)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x w)) (x y : U) :
    riemannianEDistOf g x y = riemannianEDistOf h (i x) (i y) := by
  let e := diffeomorphOntoImage i hi hj
  have hpull : g = Diffeomorph.pullbackMetricCross (h.restrictOpen hi.image) e := by
    change g = pullbackMetricOfInjectiveLocalDiffeomorph h i hi hj
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [pullbackMetricOfInjectiveLocalDiffeomorph_inner]
    exact hg z v w
  have hl := native_disc_open_local (F := F) hi.image
    (fun a => hp a _ ((chartAt F a).map_source (mem_chart_source _ _))) h
  rw [hpull, DifferentialGeometry.riemannianEDistOf_pullbackMetricCross]
  exact (native_disc_open_length hi.image hd h hl).1 (e x) (e y)

/-- Density and nullity use the same principal range. Complete only
after computing the intrinsic distance in the open image. -/
theorem native_disc_marking_restore : nativeDiscMarkingRestoreContract := by
  intro F _ _ _ U _ _ _ _ _ _ _ V _ _ _ _ _ _ g h i hi hj hp hg
    lu lv pu pv
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  have hd : DenseRange i := principal_dense (range_nonempty i) hp
  have he : Isometry i := fun x y => (principal_distance g h i hi hj hd hp hg x y).symm
  have ho : _root_.Topology.IsOpenEmbedding i :=
    .of_continuous_injective_isOpenMap hi.contMDiff.continuous hj hi.isOpenMap
  refine ⟨he, hd, ho.measurableEmbedding, ⟨ho.continuous.measurable, ?_⟩,
    disc_dense_completion i he hd⟩
  rw [Geometry.Measure.riemannianVolumeMeasure_map_of_injective_local_isometry g h i hi hj hg]
  exact Measure.restrict_eq_self_of_ae_mem (principal_full hi.image hd hp h)

end DifferentialGeometry.PDE.RicciFlow
end
