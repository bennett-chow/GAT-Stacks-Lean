/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.TangentSmoothSlice
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations
import RicciFlow.VolumeDichotomy.TangentRegularityHomothety
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations

/-! # One genuine shrinking slice suffices for the same metric soliton

The native soliton model supplies dilations between its actual slices.
Scaling the smooth metric by the squared distance ratio transports the
actual gradient soliton equation, including its positive shrinking constant.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- A full smooth shrinking realization is preserved by genuine metric
dilation; its new soliton constant is σ divided by the squared length ratio. -/
def ShrinkerSliceRealization.map_dilation
    {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    (R : ShrinkerSliceRealization (I := 𝓡 4) X) (e : X ≃ᵈ Y) :
    ShrinkerSliceRealization (I := 𝓡 4) Y := by
  let a : ℝ≥0 := Dilation.ratio e
  have ha : 0 < (a:ℝ) := NNReal.coe_pos.mpr (Dilation.ratio_pos e)
  let P : PointedRiemannianManifold.{u,0,0} (𝓡 4) :=
    { R.model with metric := scaleMetric ((a:ℝ)^2) (sq_pos_of_pos ha) R.model.metric }
  refine {
    model := P
    identify := R.identify.trans e.toEquiv
    edist_eq := ?_
    connected := R.connected
    potential := R.potential
    sigma := R.sigma / (a:ℝ)^2
    sigma_pos := div_pos R.sigma_pos (sq_pos_of_pos ha)
    soliton := gradientRicciSoliton_scaleMetric R.soliton ((a:ℝ)^2) (sq_pos_of_pos ha) }
  intro x y
  change edist (e (R.identify x)) (e (R.identify y)) =
    riemannianEDistOf (scaleMetric ((a:ℝ)^2) (sq_pos_of_pos ha) R.model.metric) x y
  rw [Dilation.edist_eq,R.edist_eq,DifferentialGeometry.edistOf_scale]
  have he : ENNReal.ofReal (Real.sqrt ((a:ℝ)^2)) = (a:ℝ≥0∞) := by
    rw [Real.sqrt_sq ha.le]
    exact ENNReal.ofReal_coe_nnreal
  exact congrArg (fun r : ℝ≥0∞ => r*riemannianEDistOf R.model.metric x y) he.symm

/-- This uses the same native metric-soliton model and the same time line;
no replacement tangent or correspondence is chosen. -/
theorem metricSoliton_shrinkerRealization_all_slices
    {I : Set ℝ} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
    (hsol : IsMetricSoliton F μ) (s : I)
    (R : ShrinkerSliceRealization (I := 𝓡 4) (F.Slice s)) :
    ∀ t : I, Nonempty (ShrinkerSliceRealization (I := 𝓡 4) (F.Slice t)) := by
  obtain ⟨hI,X,hX,hXm,hXb,⟨S⟩⟩ := hsol
  let : MetricSpace X := hX
  let : MeasurableSpace X := hXm
  let : BorelSpace X := hXb
  intro t
  let : NeZero (solitonScale s) := ⟨(solitonScale_pos (hI.neg s.2)).ne'⟩
  let : NeZero (solitonScale t) := ⟨(solitonScale_pos (hI.neg t.2)).ne'⟩
  let e : F.Slice s ≃ᵈ F.Slice t :=
    (S.slice s).toDilationEquiv |>.trans
      (ScaledMetric.dilationEquiv (solitonScale s) X).symm |>.trans
      (ScaledMetric.dilationEquiv (solitonScale t) X) |>.trans
      (S.slice t).symm.toDilationEquiv
  exact ⟨R.map_dilation e⟩

/-- The all-negative-slices geometric field reduces to one genuine smooth
shrinking realization of the supplied tangent, once its soliton field is known. -/
theorem closedTangent_shrinking_slices_of_one
    {I : Set ℝ} (T : MetricFlowPair.{u} I)
    (hsol : IsMetricSoliton (tangentNegativeFlow T) (tangentNegativeConjugate T))
    (s : T.times) (hs : (s : ℝ) < 0)
    (R : ShrinkerSliceRealization (I := 𝓡 4) (T.flow.Slice s)) :
    ∀ t : T.times, (t : ℝ) < 0 →
      Nonempty (ShrinkerSliceRealization (I := 𝓡 4) (T.flow.Slice t)) := by
  intro t ht
  exact metricSoliton_shrinkerRealization_all_slices hsol ⟨s,s.2,hs⟩ R ⟨t,t.2,ht⟩

end RicciFlow.VolumeDichotomy
